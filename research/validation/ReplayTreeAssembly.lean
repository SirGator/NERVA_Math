import Research.Model.TreeAssembly

/-! Postorder tree certificates. Integer identities of whole trees,
shapes and local rules are supplied by the canonical parser. -/
namespace ReplayTreeAssembly
open Research.TreeAssembly

structure Entry where
  tree : Research.TreeAssembly.Tree
  ident : Nat
  children : List Nat

def nat (s : String) : IO Nat := do
  let some i := s.toNat? | throw (IO.userError "invalid number")
  return i

def parse (text : String) : IO (Entry × List Nat) := do
  let mut stack : List Entry := []
  let mut all := []
  for token in text.splitOn ";" do
    let [r,children,ident] := token.splitOn "," | throw (IO.userError "invalid node")
    let n ← nat children
    if n > stack.length then throw (IO.userError "missing children")
    let taken := (stack.take n).reverse
    let name ← nat ident
    let tree := Research.TreeAssembly.Tree.node (← nat r) (taken.map Entry.tree)
    all := name :: all
    stack := ⟨tree,name,taken.map Entry.ident⟩ :: stack.drop n
  let [root] := stack | throw (IO.userError "expected one tree")
  return (root,all.drop 1)

def run (file : String) : IO Unit := do
  let mut rules : Std.HashSet Nat := {}
  let mut nested : Std.HashSet Nat := {}
  let mut shapes : Std.HashSet Nat := {}
  let mut bank := []
  let mut seenTest := false
  let mut total := 0
  let mut levels := 0
  let mut unseen := 0
  let mut newHit := 0
  let mut combined := 0
  let mut combinedHit := 0
  let mut extra := 0
  let mut extraHit := 0
  let mut viaLookup := 0
  let mut viaReader := 0
  for line in (← IO.FS.lines file) do
    let form :: data :: rest := line.splitOn "|" | throw (IO.userError "invalid entry")
    let shape ← nat form
    let (entry,desc) ← parse data
    let needed := Research.TreeAssembly.trace 16 entry.tree
    unless needed.length == desc.length + 1 do throw (IO.userError "tree truncated")
    if rest.isEmpty then
      if seenTest then throw (IO.userError "late training")
      shapes := shapes.insert shape
      for r in needed do rules := rules.insert r
      for c in desc do nested := nested.insert c
    else
      if !seenTest then
        seenTest := true
        bank := rules.toList
      let [store,pred] := rest | throw (IO.userError "missing predictions")
      total := total + 1
      if !entry.children.isEmpty then
        levels := levels + 1
        let hit := ((← nat pred) == entry.ident).toNat
        let got := (← nat store) == entry.ident
        viaLookup := viaLookup + got.toNat
        viaReader := viaReader + hit
        if entry.children.any (fun i => !nested.contains i) then
          if got then throw (IO.userError "stored unseen child")
          unseen := unseen + 1
          newHit := newHit + hit
        let available := accepts bank 16 entry.tree
        if !shapes.contains shape then
          if available then
            combined := combined + 1
            combinedHit := combinedHit + hit
          else
            extra := extra + 1
            extraHit := extraHit + hit
        else
          unless available do throw (IO.userError "known shape with unseen rule")
  unless seenTest && !rules.isEmpty do throw (IO.userError "incomplete run")
  let counts := [total,levels,viaLookup,viaReader,unseen,newHit,combined,combinedHit,extra,extraHit]
  IO.println (String.intercalate "," (counts.map toString))

end ReplayTreeAssembly

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "missing file")
  ReplayTreeAssembly.run file
