import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCommonLaw

/-! # Discharge the pair and the union in the common-bound deduction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Measure (Pr R ask askI take specialize move)
open Superhuge (both subset)
open private Line.downF Line.commonF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y p z t : Fin n} {P : HF.Formula (n+1)}

private theorem provide (dwn : Pr Γ (down U) 0) (r : Pr Γ refl 0)
    (pr : Pr Γ (pair U x y p) 0) (un : Pr Γ (union U p z) 0)
    (hx : Pr Γ (.mem x U) 0) (hy : Pr Γ (.mem y U) 0) (hz : Pr Γ (.mem z U) 0) :
    Pr Γ (bound U x y) 125 := by
  have h := includeOne dwn un hx (first r pr hx)
  have k := includeOne dwn un hy (second r pr hy)
  have both := h.andI k (of_decide_eq_true rfl)
  exact Deriv.exI (p:=andF (.mem 0 U.succ) (andF (subset x.succ 0) (subset y.succ 0))) z
    (hz.andI both (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

private theorem afterPair (dwn : Pr Γ (down U) 0) (r : Pr Γ refl 0)
    (pr : Pr Γ (pair U x y p) 0) (un : Pr Γ (unions U) 0)
    (hx : Pr Γ (.mem x U) 0) (hy : Pr Γ (.mem y U) 0) (hp : Pr Γ (.mem p U) 0)
    (no : Pr Γ ((bound U x y).imp .bot) 0) : Pr Γ .bot 135 := by
  let G := union U.succ p.succ 0
  have h : Pr Γ ((HF.Formula.mem p U).imp (ask U G)) 2 := specialize un p (of_decide_eq_true rfl)
  refine reject (e:=126) (Measure.ap h hp) (of_decide_eq_true rfl) ?_
  have j := enter Γ U G
  have u := provide (U:=U.succ) (p:=p.succ) (x:=x.succ) (y:=y.succ) (z:=0)
    (move j dwn) (move j r) (move j pr) (take List.mem_cons_self)
    (move j hx) (move j hy) (take (.tail _ List.mem_cons_self))
  exact Measure.ap (move j no) u

private theorem refuted (dwn : Pr Γ (down U) 0) (r : Pr Γ refl 0)
    (pr : Pr Γ (pairs U) 0) (un : Pr Γ (unions U) 0)
    (hx : Pr Γ (.mem x U) 0) (hy : Pr Γ (.mem y U) 0)
    (no : Pr Γ ((bound U x y).imp .bot) 0) : Pr Γ .bot 144 := by
  have first := Measure.ap (specialize pr x (of_decide_eq_true rfl)) hx
  let P := pair U.succ x.succ y.succ 0
  have b : Pr Γ ((HF.Formula.mem y U).imp (ask U P)) 5 :=
    specialize first y (of_decide_eq_true rfl)
  refine reject (e:=135) (Measure.ap b hy) (of_decide_eq_true rfl) ?_
  have j := enter Γ U P
  exact afterPair (U:=U.succ) (p:=0) (x:=x.succ) (y:=y.succ)
    (move j dwn) (move j r) (take List.mem_cons_self) (move j un) (move j hx)
    (move j hy) (take (.tail _ List.mem_cons_self)) (move j no)

def assumptions : List (HF.Formula 1) :=
  [Line.downF,Prepared.Tag.closedAt (PureZFCore.sentence .pairing),
    Prepared.Tag.closedAt (PureZFCore.sentence .union),refl]

theorem proof : Pr assumptions Line.commonF 166 := by
  let C := (assumptions.map (rename Fin.succ)).map (rename Fin.succ)
  let D := (bound 2 1 (0 : Fin 3)).imp .bot :: HF.Formula.mem 0 2 :: HF.Formula.mem 1 2 :: C
  have a : Pr D (down 2) 0 :=
    take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have r : Pr D refl 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  have b : Pr D (pairs 2) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have c : Pr D (unions 2) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have no := refuted (x:=1) (y:=0) a r b c
    (take (.tail _ (.tail _ List.mem_cons_self))) (take (.tail _ List.mem_cons_self))
    (take List.mem_cons_self)
  exact no.impI.classical.impI.impI.allI.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem small : ∀ v ∈ assumptions, depth v ≤ 2^220 := by
  intro v i
  simp only [assumptions,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl <;> decide +kernel

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Common
end
