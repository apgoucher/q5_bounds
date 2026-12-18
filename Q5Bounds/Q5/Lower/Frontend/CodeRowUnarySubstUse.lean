import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstAlign

/-! # Universal introduction and elimination for substitution rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Strong (Pf pad get carry fit ap room bind)
open Rejection.Probe.Logic.Special.Alignment (payload payloadMap)
open private Line.rename_comp Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U V T D N v i a w t s x y z g : Fin n} {formula : Bool}

theorem compareUse (h : Pf Γ (compare formula U T D N v z x y) d)
    (w : Pf Γ (aligned U T N v z s t) e) :
    Pf Γ (payload formula U T D s t x y) (max d e+10) := by
  have sz := compareSize formula U T D N v z x y
  have p := (h.allE s).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at p
  rw [compare,depth] at sz
  have k := (p.allE t).enlarge (max_le le_rfl (fit (by
    rw [depth,GraphKit.depth_rename]
    rw [depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,alignedMap,payloadMap] at k
  exact pad (ap k w) (by omega)

theorem compareIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ s t,
    Pf Δ (aligned (f U) (f T) (f N) (f v) (f z) s t) 0 →
    Pf Δ (payload formula (f U) (f T) (f D) s t (f x) (f y)) d) :
    Pf Γ (compare formula U T D N v z x y) (d+10) := by
  let R := aligned U.succ.succ T.succ.succ N.succ.succ v.succ.succ z.succ.succ 1 0
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (bind H R)
  have p := body j 1 0 (get List.mem_cons_self)
  have size := compareSize formula U T D N v z x y
  apply p.impI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [compare,depth] at size
  simp only [depth,R,Function.comp_apply] at size ⊢
  unfold Strong.K
  omega

theorem validAt (h : Pf Γ (valid U T N v) d) (live : Pf Γ (.mem t U) e) :
    Pf Γ (assign U T N v t) (max d e+8) := by
  have a := (h.allE t).enlarge
    (max_le le_rfl (fit ((validSize ..).trans (by decide)))) le_rfl
  rw [rename,rename,assignMap] at a
  exact pad (ap a live) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
