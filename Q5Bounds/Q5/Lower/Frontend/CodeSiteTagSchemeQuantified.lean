import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeLiteral
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWalk

/-! # Quantifiers in scheme patterns at live stacks

Each new stack is passed to the client with its ordered pair law and
liveness, along with the child code found by opening the quantifier.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (allAt someAt)
open Strong (Pf K pad extra carry get fit)
open Row.MP (sat satMap satDepth)
open Row.Unary.Alignment.Lift (allE someIntro)
open Gate (atSomeStack atSomeStackMap atSomeStackSize)
open SetArithmetic (rename)
open GraphKit (depth)
open Probe.Logic (Read)
local instance : MatrixEval.Coding Pattern := ⟨.lit, .node⟩

variable {n d e : Nat} {Γ : List (HF.Formula n)}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Q : HF.Formula n}
  {a X Y Z W σ h v : Fin n} {Λ : List (HF.Formula 0)} {p : Pattern}

theorem underAll (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (allAt p) a)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ h v b,
      Pf Δ (.mem h (f (s 2))) 0 → Pf Δ (ordered h (f σ) v) 0 →
      Pf Δ (.mem v (f (s 2))) 0 → Pf Δ (number b) 0 →
      Read Δ (f X) (f Y) (f Z) (f W) p b → Pf Δ (sat (f (s 2)) (f (s 3)) b v) d) :
    Pf Γ (sat (s 2) (s 3) a σ) (max d (2^233)+40000) := by
  obtain ⟨b,nb,sub,eq⟩ := literalAll B live na read
  have z : Pf Γ (onStacks (s 2) (s 3) b σ) (d+20000) := by
    refine Walk.allI B.ground live ?_
    intro m Δ f ext h v lh pair lv
    exact go ext h v (f b) lh pair lv (Row.MP.numMap ext nb) (sub.map ext)
  have sm := onStacksSize (s 2) (s 3) b σ
  exact pad (eq.symm.use z (fit (by rw [depth,satDepth];omega))) (by omega)

theorem underSome (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (someAt p) a)
    (lh : Pf Γ (.mem h (s 2)) 0)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ v b, Pf Δ (ordered (f h) (f σ) v) 0 →
      Pf Δ (.mem v (f (s 2))) 0 → Pf Δ (number b) 0 →
      Read Δ (f X) (f Y) (f Z) (f W) p b → Pf Δ (sat (f (s 2)) (f (s 3)) b v) d) :
    Pf Γ (sat (s 2) (s 3) a σ) (max d (2^233)+40000) := by
  obtain ⟨b,nb,sub,eq⟩ := literalSome B live na read
  have sm := atSomeStackSize (s 2) (s 3) b σ
  have z : Pf Γ (atSomeStack (s 2) (s 3) b σ) (d+72+20000) := by
    refine Walk.withStack B.ground live lh sm ?_
    intro m Δ f ext v pair lv
    rw [atSomeStackMap]
    exact someIntro (carry ext lh) pair
      (go ext v (f b) pair lv (Row.MP.numMap ext nb) (sub.map ext))
  exact pad (eq.symm.use z (fit (by rw [depth,satDepth];omega))) (by omega)

theorem readAllAt (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (allAt p) a)
    (hA : Pf Γ (sat (s 2) (s 3) a σ) e) (lh : Pf Γ (.mem h (s 2)) 0)
    (o : Pf Γ (ordered h σ v) 0) :
    ∃ b, Pf Γ (number b) 0 ∧ Read Γ X Y Z W p b ∧
      Pf Γ (sat (s 2) (s 3) b v) (max e (2^233)+40000) := by
  obtain ⟨b,nb,sub,eq⟩ := literalAll B live na read
  let S := onStacks (s 2) (s 3) b σ
  have sm := onStacksSize (s 2) (s 3) b σ
  have t := eq.use hA (fit (by rw [depth,satDepth];omega))
  have z := allE (get (p:=S) (Γ:=S :: Γ) List.mem_cons_self) (extra S lh) (extra S o)
  exact ⟨b,nb,sub,pad (z.inlineProof t) (by omega)⟩

theorem readSome (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (someAt p) a)
    (hA : Pf Γ (sat (s 2) (s 3) a σ) e) (sm : depth Q ≤ 500)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ h v b,
      Pf Δ (.mem h (f (s 2))) 0 → Pf Δ (ordered h (f σ) v) 0 →
      Pf Δ (.mem v (f (s 2))) 0 → Pf Δ (number b) 0 →
      Read Δ (f X) (f Y) (f Z) (f W) p b → Pf Δ (sat (f (s 2)) (f (s 3)) b v) 0 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (max e (2^233)+d+40000) := by
  obtain ⟨b,nb,sub,eq⟩ := literalSome B live na read
  let S := atSomeStack (s 2) (s 3) b σ
  have sb := atSomeStackSize (s 2) (s 3) b σ
  have t := eq.use hA (fit (by rw [depth,satDepth];omega))
  have z : Pf (S :: Γ) Q (8448+d+20000) := by
    refine Walk.withSome (x:=b) (U:=s 2) (D:=s 3) (t:=σ) (get List.mem_cons_self) sm ?_
    intro m Δ f e h v lh o hb
    have e₀ : Force.extend f Γ Δ := Force.comp (Force.addContext Γ S) e
    have lv := liveStack (B.ground.map e₀) (pad (carry e₀ live) (by decide)) lh o
    let P := HF.Formula.mem v (f (s 2))
    have ext := Force.comp e₀ (Force.addContext Δ P)
    exact (go ext h v (f b) (extra P lh) (extra P o) (get List.mem_cons_self)
      (Row.MP.numMap ext nb) (sub.map ext) (extra P hb)).inlineProof lv
  exact pad (z.inlineProof t) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
