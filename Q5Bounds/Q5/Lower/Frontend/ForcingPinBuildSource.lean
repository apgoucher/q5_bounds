import Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildRaw

/-! # The first source law from the anchor and the carrier at u -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF dep_cut regularF dep_relation carrierF relationF stepF)
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Pin.reg from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep

namespace PinBuild
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {t p a b u B L s : Fin n}

theorem firstData {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (regularF (j 1)) 512 ∧ Pf Γ (level (j 1) (j 7)) 512 := by
  have b := Given.mk h ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have g := Given.left (Given.split b)
  have k := Given.left (Given.split (Given.left (Given.split g)))
  have t := Given.right (Given.split g)
  have u := Given.right (Given.split t)
  have w := Given.right (Given.split u)
  have z := Given.pf (Given.left (Given.split (Given.left (Given.split w))))
  rw [Line.rename_comp,SetArithmetic.two_map] at z
  exact ⟨Pin.reg k (by decide),pad z (by decide)⟩

theorem carryCarrier (i : Force.extend f Γ Δ) (v : Pf Γ (Pin.carrier B s) 48) :
    Pf Δ (Pin.carrier (f B) (f s)) 48 := by
  have k := carry i v
  rw [Pin.carrier,Line.rename_comp,SetArithmetic.two_map] at k
  exact k

theorem sourceDepth : depth Saved.sourceF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and] at h
  omega

/-- Open two condition variables and the membership and cut hypotheses.
The parameters may coincide under any substitution. -/
theorem closeCut {d : Nat} (B t L : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ p a, Pf Δ (.mem p (f B)) 0 → Pf Δ (cutF p (f t) a) 0 →
        Pf Δ (.mem a (f L)) d) :
    Goal Γ (.all (.all (.imp (.mem 1 B.succ.succ) ((cutF 1 t.succ.succ 0).imp
      (.mem 0 L.succ.succ))))) (d+12) := by
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply done
  apply body (f:=Fin.succ ∘ Fin.succ) _ 1 0
  · exact get (.tail _ List.mem_cons_self)
  · exact get List.mem_cons_self
  · intro v i
    rw [←Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem i)))

theorem source {σ : Fin 10 → Fin n} (k : Ground Γ)
    (reg : Pf Γ (regularF (σ 8)) 512) (lev : Pf Γ (level (σ 8) (σ 0)) 512)
    (v : Pf Γ (Pin.carrier (σ 1) s) 48) :
    Pf Γ (rename σ Saved.sourceF) (2^100+76) := by
  suffices g : Goal Γ (rename σ Saved.sourceF) (2^100+76) from
    g ((depth_rename ..).le.trans sourceDepth)
  simp only [Saved.sourceF,rename,renCut]
  apply closeCut (d:=2^100+64) (σ 1) (σ 8) (σ 0)
  intro m Δ f i p a vp cut
  have h := carry i reg
  have j := carry i lev
  rw [renReg] at h
  rw [renLevel] at j
  exact inFirst (k.map i) h j (carryCarrier i v) vp cut

/-- This conjunct of the 23-slot matrix can be proved before the
mixes or name witnesses have been chosen. -/
theorem middleSource {Ω : List (HF.Formula 1)} {Γ : List (HF.Formula 23)}
    (i : Force.extend (shiftSlots 19 4) (Five.context (setupTheory Ω)) Γ) :
    Pf Γ (rename Five.middleSlots Saved.sourceF) (2^100+76) := by
  obtain ⟨a,b⟩ := firstData (Five.graphFacts i).1
  exact source (σ:=Five.middleSlots) ((Five.groundAt Ω).map i)
    a b (Five.tables i).u.carrier

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
