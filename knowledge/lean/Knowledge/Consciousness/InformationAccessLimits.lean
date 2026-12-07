import Mathlib

/-!
# Access channels, broadcast collisions and task availability

Sources / inspiration: MATHLIB, GNWT, AI-CONSCIOUSNESS.
Draft v0.3: original abstraction, uncompiled; theorem bodies are proof attempts.
Open propositions do not assert their own truth.
-/

namespace Knowledge.Consciousness.InformationAccessLimits

def Broadcast (workspace : S → W) (read : I → W → Y) (s : S) : I → Y := fun i=>read i (workspace s)
def Accessible (workspace : S → W) (target : S → Y) : Prop := ∃ f : W → Y, ∀ s, f (workspace s)=target s
def JointAccess (workspace : S → W) (a : S → A) (b : S → B) : Prop := ∃ f : W → A × B, ∀ s, f (workspace s)=(a s,b s)
theorem broadcast_collision (workspace : S → W) (r : I → W → Y) (a b : S) (h : workspace a=workspace b) : Broadcast workspace r a=Broadcast workspace r b := by funext i; simp [Broadcast,h]
theorem joint_access_left (w : S → W) (a : S → A) (b : S → B) (h : JointAccess w a b) : Accessible w a := by obtain ⟨f,hf⟩:=h; exact ⟨fun x=>(f x).1,fun s=>congrArg Prod.fst (hf s)⟩
theorem joint_access_right (w : S → W) (a : S → A) (b : S → B) (h : JointAccess w a b) : Accessible w b := by obtain ⟨f,hf⟩:=h; exact ⟨fun x=>(f x).2,fun s=>congrArg Prod.snd (hf s)⟩
theorem access_pair (w : S → W) (a : S → A) (b : S → B) (h : Accessible w a) (k : Accessible w b) : JointAccess w a b := by obtain ⟨f,hf⟩:=h; obtain ⟨g,hg⟩:=k; exact ⟨fun x=>(f x,g x),fun s=>by simp [hf,hg]⟩
def EmergentBroadcastTarget (transition : S → S) (read : I → S → Y) (encode : S → W) : Prop := ∀ i, ∃ d : W → Y, ∀ s, d (encode s)=read i (transition s)

end Knowledge.Consciousness.InformationAccessLimits
