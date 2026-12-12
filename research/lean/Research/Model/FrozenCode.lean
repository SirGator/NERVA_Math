-- Compiled from the frozen register programs, SHA-256 of manifest eb16fdbacf697923255d882dc0eb0a2b2589668aad85860c84f89d7e4db26889
namespace Research.Generated

def trace (f : Int → Int → Int) (s : Int) : List Int → List Int
  | [] => []
  | x :: xs => f s x :: trace f (f s x) xs

def reduce (f : Int → Int → Int) : List Int → Option Int
  | [] => none
  | x :: xs => some ((x :: xs).foldl f x)

def step0 (state item : Int) : Int := (item + (if 0 < state then state else 0))
def solve0 (xs : List Int) : Option Int :=
  if xs.isEmpty then none else some (xs.foldl step0 0)

def step1 (state item : Int) : Int := (item + (if 0 < state then 0 else state))
def solve1 (xs : List Int) : Option Int :=
  if xs.isEmpty then none else some (xs.foldl step1 0)

def step2 (state item : Int) : Int := (if state < item then item else state)
def solve2 (xs : List Int) : Option Int :=
  reduce step2 (trace step0 0 xs)

def step3 (state item : Int) : Int := (if state < item then state else item)
def solve3 (xs : List Int) : Option Int :=
  reduce step3 (trace step1 0 xs)

def solve4 (xs : List Int) : Option Int := do
  let a ← solve2 xs
  let b ← solve3 xs
  pure (a - b)

-- SHA-256 of installed repair manifest 3a6dc51a370748b492547b945d99f89f9bfb0c542ea2e59ee91a89a83bdd3e01
def patch : List Int → Option Int
  | [] => none
  | first :: xs => solve2 ((first :: xs).map fun item => (item - first))

-- SHA-256 of gauge repair manifest 7bba31e45c216ed7a0a0c581dc9b7a8f1d7eaf89bb10505343874679d6a5e8b0
def levelStep (state item : Int) : Int := (if state < item then item else state)
def gap (state item : Int) : Int := (state - item)
def gauge : List Int → Option Int
  | [] => none
  | first :: xs => reduce levelStep (List.zipWith gap
      (trace levelStep first (first :: xs)) (first :: xs))

end Research.Generated
