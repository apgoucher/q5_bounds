import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateChildHit

/-! # Extending any numerical stack answer to its successor -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open private nextBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofNext

private theorem nextHit (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (c : SuccCode Γ x y z o t a b)
    (ny : Pf Γ (number y) 0) (nw : Pf Γ (number w) 0)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (step : Pf Γ (successor u v) 0)
    (fw : Pf Γ (finite W) 24) (ok : Pf Γ (accepts (combined Rest.rest) W) 24)
    (child : Pf Γ (entryF 0 W x w u) 36) :
    Pf Γ (CanHit (combined Rest.rest) 0 y w v) (8136+2^237) := by
  let ρ : Fin 10 → Fin n := Fin.cases v (Fin.cases w (Fin.cases y (Fin.cases b
    (Fin.cases a (Fin.cases x (Fin.cases t (three o z W)))))))
  have input : Policy.Input .next Γ ρ := by
    change Policy.assumptions Γ ρ 6 nextBody
    simp only [nextBody,Policy.assumptions,Line.rename_num,Line.rename_pair]
    exact ⟨c.zero,c.one,c.two,c.first,c.second,c.code,trivial⟩
  have out : Pf Γ (rename ρ Policy.next.result) 8136 := by
    change Pf Γ (rename ρ (nextResult 9 5 1 0 7)) _
    rw [nextResultMap]
    change Pf Γ (nextResult W x w v o) _
    refine Fits.some (d:=8124) u ?_ ((nextResultSize ..).trans (by decide))
    rw [Line.rename_and,entryMap,Line.rename_plus]
    exact (done child).and (done (plusOne B.basis c.one nu step))
  exact input.hit B reg.union add (W:=W) rfl ny.arithmetic nw.arithmetic nv.arithmetic
    fw ok out

theorem succHit (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (c : SuccCode Γ x y z o t a b)
    (ny : Pf Γ (number y) 0) (nw : Pf Γ (number w) 0)
    (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (step : Pf Γ (successor u v) 0)
    (hit : Pf Γ (CanHit (combined Rest.rest) 0 x w u) d) :
    Pf Γ (CanHit (combined Rest.rest) 0 y w v) (d+2^237+9000) := by
  let L := (CanHit (combined Rest.rest) 0 y w v).imp .bot
  let i := Force.addContext Γ L
  have fail : Pf (L::Γ) .bot (d+(8136+2^237+1)+200) := by
    refine withHit (d:=8136+2^237+1) (by decide : 0 ≤ 1) (extra L hit) ?_
    intro m Δ f e W fw ok row
    have j := Force.comp i e
    have out := nextHit (B.map j) reg add (c.map j) (Row.MP.numMap j ny)
      (Row.MP.numMap j nw) (Row.MP.numMap j nu) (Row.MP.numMap j nv) (carry j step)
      fw ok row
    have deny := carry e (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact ap deny out
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=0) (by decide) y w v
  apply fail.impI.classical.enlarge _ (by omega)
  simp only [price,K,L,depth];omega

theorem useTotal (h : Pf Γ (total (combined Rest.rest) U T σ N w x u) 0)
    (la : Pf Γ (.mem a U) 0) (na : Pf Γ (number a) 0)
    (valid : Pf Γ (Assigned (combined Rest.rest) T σ N w a) 0) :
    Pf Γ (CanHit (combined Rest.rest) 0 x a u) 5 := by
  have sm := totalSize (Prefix.sizeGood.trans (by decide)) U T σ N w x u
  have a := (h.allE a).enlarge (max_le le_rfl (Strong.fit (sm.trans (by decide)))) le_rfl
  rw [rename,rename,rename,Line.rename_number,rename,assignedMap,canHitMap] at a
  exact ap (ap (ap a la) na) valid

theorem succTotal (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (c : SuccCode Γ x y z o t a b)
    (ny : Pf Γ (number y) 0) (nu : Pf Γ (number u) 0) (nv : Pf Γ (number v) 0)
    (step : Pf Γ (successor u v) 0)
    (child : Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w x u) 0) :
    Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w y v) (2^237+10000) := by
  let L := HF.Formula.mem 0 (s 2).succ
  let Z := number (0 : Fin (n+1))
  let A := Assigned (combined Rest.rest) (s 4).succ σ.succ N.succ w.succ 0
  let Δ := L :: Γ.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ L)
    (Force.comp (Force.addContext Δ Z) (Force.addContext (Z::Δ) A))
  have child' := carry e child
  rw [totalMap] at child'
  have curr : Pf (A::Z::Δ) Z 0 := get (.tail _ List.mem_cons_self)
  have value := useTotal (a:=0) child' (get (.tail _ (.tail _ List.mem_cons_self))) curr
    (get List.mem_cons_self)
  have h := succHit (B.map e) reg add (c.map e) (Row.MP.numMap e ny) curr
    (Row.MP.numMap e nu) (Row.MP.numMap e nv) (carry e step) value
  exact pad ((done h).imp.imp.imp.all
    ((totalSize (Prefix.sizeGood.trans (by decide)) (s 2) (s 4) σ N w y v).trans (by decide)))
    (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
