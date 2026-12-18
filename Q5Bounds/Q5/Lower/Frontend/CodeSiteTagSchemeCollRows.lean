import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollFilter
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}
variable {X R : Fin n}

theorem filter (h : Order.closed n (RawSeparate.sepF H) ∈ Γ) (U D p X : Fin n)
    (sm : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ R, Rows Δ (f U) (f D) (f p) (f X) R → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+100) := by
  let σ := four U D p X
  let P := Strong.law H U.succ 0 (Fin.succ ∘ σ)
  have j := Strong.bind Γ P
  have g : Rows (P :: Γ.map (rename Fin.succ)) U.succ D.succ p.succ X.succ 0 := by
    unfold P σ
    rw [four_map]
    exact get List.mem_cons_self
  have s := Hdepth.trans (by decide : 210 ≤ 1000)
  exact pad ((Strong.separate h s U σ).exE (p:=P) (q:=Q) (go j 0 g)
    (Strong.room ((Strong.subsetSize s U σ).trans (by decide)))
    (by unfold Strong.K price; omega)) (by omega)

theorem Rows.atPair (h : Rows Γ U D p X R) (r : Fin n) :
    Pf Γ ((HF.Formula.mem r R).imp (andF (.mem r U) (check U D p X r))) 26 ∧
    Pf Γ ((andF (.mem r U) (check U D p X r)).imp (.mem r R)) 26 := by
  let σ := four U D p X
  have small := Hdepth.trans (by decide : 210 ≤ 1000)
  have b := Strong.rowSize small U.succ R.succ (Fin.succ ∘ σ) 0
  unfold Rows at h
  have t := (h.allE r).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row H U.succ R.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at t
  have u := fit ((Strong.rowSize small U R σ r).trans (by decide))
  have a : Pf Γ (Strong.row H U R σ r) 2 := t
  have z := And.intro (a.left u) (a.right u)
  simp only [Strong.part,σ,testH] at z
  exact z

theorem Rows.contained (h : Rows Γ U D p X R) (m : Pf Γ (.mem r R) 0) :
    Pf Γ (.mem r U) 256 := by
  exact pad ((ap (h.atPair r).1 m).left (fit (p:=andF (.mem r U) (check U D p X r)) (by rw [depth_and,depth,checkDepth]; decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
