import Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareFields

/-! # Constructing the verifier request from a prepared row

First prove the change of the existential matrix for arbitrary input.
Only the producer of the prepared names needs the input test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepare
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)

variable {Ω : List (HF.Formula 1)}

private theorem applyMap {p q : HF.Formula 12} {t : HF.Formula 1}
    (h : Proof (p :: raised Ω) q (H+249)) (eq : t = eleven q)
    (hp : price (eleven p) + 128 ≤ K) (ht : price t + 128 ≤ K) :
    Deriv (eleven p :: Ω) t K (H+909) := by
  subst t
  exact mapEleven h ((Nat.add_le_add_left (by decide : 64 ≤ 128) _).trans hp)
    ((Nat.add_le_add_left (by decide : 64 ≤ 128) _).trans ht)

theorem Laws.request (L : Laws Ω) :
    Deriv (eleven prepared :: Ω) Link.requestF K (H+909) :=
  applyMap L.openTests rfl blockPrice requestPrice

private theorem applyPrepared {p q input t : HF.Formula 1}
    (core : Deriv (input :: Ω) p K H) (use : Deriv (p :: Ω) q K (H+909))
    (eq : t = .imp input q) (prod : price p + 128 ≤ K) (target : price t + 128 ≤ K) :
    Deriv Ω t K (2^254) := by
  subst t
  have b : Deriv (p :: input :: Ω) q K (H+909) := by
    apply use.weaken
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ hu)
  apply (core.cut b).impI.enlarge
  · simp only [price,depth] at prod target ⊢; omega
  · decide

theorem setup (core : Deriv (Line.acceptable :: Ω) (eleven prepared) (2^256) (2^253))
    (laws : Laws Ω) : Deriv Ω Link.construction (2^256) (2^254) :=
  applyPrepared core laws.request rfl blockPrice constructionPrice

end Q5Bounds.Frontend.SetProof.Prepare
end
