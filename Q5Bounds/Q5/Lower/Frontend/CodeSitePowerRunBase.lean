import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortBase

/-! # Passing to refinements when proving a step or a graph entry

Both tests are negative formulas with a persistent antecedent. Consequently
a positive instance at any stronger condition refutes the challenge. -/

set_option pp.maxSteps 1500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid checkAt)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open Decide (carryCheck)
open HeadForcing.Dependent (Link History nextLaw)
open HeadForcing.Dependent.Transition (GoodAt StepAt prefixArgs prefixMap validStep validPrefix)
open HeadForcing.Dependent.Transition.Short (Rules linkSlots carryLink belowLink)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U B T D u v t x y z i j a b c I J p q r s κ σ X Y : Fin n}

namespace RunProof

variable {P : HF.Formula k} {ρ : Fin k → Fin n}

def Challenge (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (ρ : Fin k → Fin n) (P : HF.Formula k) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^243) →
      Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ ρ) P) d →
      Pf Δ .bot (max d (2^244) + 2000)

theorem rejectChallenge (o : Force.Preorder Γ w) (g : Guarded P)
    (sz : depth (P.imp .bot) ≤ 140) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (tr p w.carrier w.order ρ P) 0) (d : Nat) :
    Challenge Γ w p ρ (P.imp .bot) d := by
  intro m Δ f b q vq qp yes
  have sp : depth P ≤ 140 := by rw [depth] at sz; omega
  have low : Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ ρ) P) (2^244) := by
    have ins := Force.addContext Δ (edge (w.map f) q (f p))
    have l := descend ((o.map b).map ins) g sp (carryValid ins (carryValid b vp))
      (carryValid ins vq) (get List.mem_cons_self) (carryAt ins (carryAt b h))
    exact pad (l.inlineProof qp) (by omega)
  exact pad (applyAt sz yes vq (ap ((o.map b).refl q) vq) low) (by omega)

theorem stepSlots (f : Fin n → Fin m) :
    f ∘ Fin.cases y (prefixArgs i s U B T D) =
      Fin.cases (f y) (prefixArgs (f i) (f s) (f U) (f B) (f T) (f D)) := by
  rw [← prefixMap]
  exact funext (Fin.cases rfl (fun _ => rfl))

theorem carryStep (b : Force.extend f Γ Δ) (h : Pf Γ (StepAt w p i s y U B T D) d) :
    Pf Δ (StepAt (w.map f) (f p) (f i) (f s) (f y) (f U) (f B) (f T) (f D)) d := by
  have a := carryAt (a:=validStep) b h
  rw [stepSlots] at a
  exact a

def RejectStep (Γ : List (HF.Formula n)) (w : Site n) (p i s y U B T D : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^243) →
      Pf Δ (StepAt (w.map f) q (f i) (f s) (f y) (f U) (f B) (f T) (f D)) d →
      Pf Δ .bot (max d (2^244) + 2000)

theorem proveStep (o : Force.Preorder Γ w) (d : Nat)
    (h : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 0 →
        RejectStep Δ (w.map f) q (f i) (f s) (f y) (f U) (f B) (f T) (f D) d →
        Pf Δ .bot e) : Pf Γ (StepAt w p i s y U B T D) (e+10) := by
  unfold StepAt validStep HeadForcing.Dependent.Transition.next andF
  apply introAt _ (by decide +kernel)
  intro l Ξ g a q vq qp bad
  rw [stepSlots] at bad
  have v : Pf Ξ (Force.valid (w.map g) q) 512 := pad vq (by decide)
  refine h a q v qp ?_
  intro j Θ k b r vr rq yes
  refine rejectChallenge (ρ:=Fin.cases (g y) (prefixArgs (g i) (g s) (g U) (g B) (g T) (g D)))
    (o.map a) .arrow (by decide +kernel) v bad d b r vr rq ?_
  rw [stepSlots]
  exact yes

end RunProof
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

