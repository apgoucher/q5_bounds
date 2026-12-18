import Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
import Q5Bounds.Q5.Lower.GraphNameSet
import Q5Bounds.Q5.Lower.Frontend.CodeNumericNames

/-! # A child reuses both membership witnesses of the name domain -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.NameChild
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get ap pad)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Frontend.SetProof.Order Q5Bounds.Frontend.SetProof.Order.Compose
variable {n m d e r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {σ : Fin n → Fin m} {s t a b c x y z u v w : Fin n}

open GraphKit

private def clean (C S : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 S.succ) (.all (.all (.imp (entry 2 1 0)
    (andF (.mem 1 S.succ.succ.succ)
      (.all (.imp (doubleton 0 0 1) (.mem 0 C.succ.succ.succ.succ))))))))

private def family (x C : Fin n) :=
  ex (andF (.mem x.succ 0) (clean C.succ 0))

private def carrier (C t : Fin n) :=
  rename (two C t) (Orders.setF Orders.carrierF)

private def certified (x t : Fin n) :=
  ex (andF (carrier 0 t.succ) (family x.succ 0))

private def eligible (x t : Fin n) := andF (inLevelF x t) (certified x t)

private theorem renCarrier (σ : Fin n → Fin m) (C t : Fin n) :
    rename σ (carrier C t) = carrier (σ C) (σ t) := by
  rw [carrier,Line.rename_comp,SetArithmetic.two_map]
  rfl

private theorem renFamily (σ : Fin n → Fin m) (x C : Fin n) :
    rename σ (family x C) = family (σ x) (σ C) := rfl

private theorem renCertified (σ : Fin n → Fin m) (x t : Fin n) :
    rename σ (certified x t) = certified (σ x) (σ t) := by
  rw [certified,Line.rename_ex,Line.rename_and,renCarrier,renFamily]
  rfl

private theorem readEligible (x t : Fin n) :
    rename (two x t) NameTests.eligible = eligible x t := by
  rw [NameTests.eligible,Line.rename_and,renIn,Line.rename_ex,Line.rename_and,
    Line.rename_comp,SetArithmetic.two_map]
  rfl

private theorem smallNames : depth NameTests.nameSet ≤ 430 := by
  have cond : depth Orders.carrierF ≤ 380 := Orders.dep_relation (1 : Fin 2) 0 0
  have decl : depth (Orders.setF Orders.carrierF) ≤ 390 := by
    simp only [Orders.setF,depth,depth_and,depth_rename]
    omega
  apply Orders.dep_set
  have sub : depth (family (Fin.succ (0 : Fin 2)) 0) ≤ 100 := of_decide_eq_true rfl
  have spec := depth_rename (two (0 : Fin 2) 1) NameTests.eligible
  rw [readEligible] at spec
  have rank := Orders.dep_in (0 : Fin 2) 1
  simp only [eligible,certified,carrier,depth_and,depth_ex,depth_rename] at spec
  omega

private theorem atName (h : Pf Γ (rename (two u t) NameTests.nameSet) d) (x : Fin n) :
    Hit Γ (iffF (.mem x u) (eligible x t)) (d+2) := by
  have a := Hit.mk h ((depth_rename _ _).le.trans smallNames)
  simp only [NameTests.nameSet,Orders.setF,rename,Line.rename_and,
    Line.rename_comp,SetArithmetic.two_map] at a
  have i := a.atSlot x
  simp only [Line.rename_and,rename,Line.rename_comp,SetArithmetic.two_map] at i
  rw [← readEligible]
  exact i

private theorem familyDown (h : Hit Γ (family x a) d) (j : Pf Γ (entry x y c) e) :
    Pf Γ (family y a) (max d e+256) := by
  let P := andF (.mem x.succ 0) (clean a.succ 0)
  have r := h.opened.right
  have l := (r.atSlot x.succ).ap h.opened.left.pf
  have i := (l.atSlot y.succ).atSlot c.succ
  have e' : Pf (P :: Γ.map (rename Fin.succ)) (entry x.succ y.succ c.succ) e :=
    Force.carry (added P Γ) j
  have mem := (i.ap e').left.pf
  apply pad (d:=max d (max e 40+80)+48) _ (by omega)
  refine h.elim (e:=max e 40+80) ?_ (of_decide_eq_true rfl)
  rw [renFamily]
  apply Goal.raise (d:=max (max 31 e+1+24) 24+24+12) _ (by omega)
  apply Goal.witness (P:=andF (.mem y.succ.succ 0) (clean a.succ.succ 0)) 0
  rw [Line.rename_and]
  exact (done mem).leftRight (done r.pf)

private theorem certifiedDown (h : Hit Γ (certified x t) d) (j : Pf Γ (entry x y c) e)
    (size : depth (certified y t) ≤ 430) :
    Pf Γ (certified y t) (max d e + 420) := by
  let P := andF (carrier 0 t.succ) (family x.succ 0)
  have i := h.opened.left
  have hit := familyDown h.opened.right (c:=c.succ) (y:=y.succ) (Force.carry (added P Γ) j)
  apply pad (d:=max d (max 24 (max 24 e+256)+24+12)+48) _ (by omega)
  refine h.elim (e:=max 24 (max 24 e+256)+24+12) ?_ size
  rw [renCertified]
  apply Goal.witness (P:=andF (carrier 0 t.succ.succ) (family y.succ.succ 0)) 0
  rw [Line.rename_and,renCarrier,renFamily]
  exact (done i.pf).leftRight (done hit)

/-- A valid tag is unnecessary once we have the entry. -/
theorem ofEntry (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (names : Pf Γ (rename (two u t) NameTests.nameSet) e)
    (i : Pf Γ (.mem x u) 512) (j : Pf Γ (entry x y c) 24) :
    Pf Γ (.mem y u) (max (max d e) (2^100) + 4100) := by
  have given := (atName names x).left.ap i
  have dest := (atName names y).right
  have sz := dest.assume.right.size
  have low := entryRank k o given.left.pf j
  have high := certifiedDown given.right j sz
  exact pad (ap dest.pf (((done low).leftRight (done high)) dest.assume.size)) (by omega)

end Q5Bounds.Frontend.SetProof.Decide.NameChild

namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Frontend.SetProof.Order.Compose
open Force (Pf Site named pad)
open Atoms.EqLogic (activeDepth)

variable {n d e : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p x y t : Fin n}

private theorem underTag {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

theorem NameChild.ofActive (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (domain : Pf Γ (rename (two w.names t) GraphKit.NameTests.nameSet) e)
    (i : Pf Γ (named w x) 512) (j : Pf Γ (Atoms.EqLogic.active w p y x) 512) :
    Pf Γ (named w y) (max (max d e) (2^100) + 4200) := by
  have hit := Hit.mk j (small (activeDepth ..))
  apply pad (d:=max 512 (max (max d e) (2^100)+4100)+48) _ (by omega)
  refine hit.elim (e:=max (max d e) (2^100)+4100) ?_ (of_decide_eq_true rfl)
  have f := underTag hit
  have a := Force.carry f domain
  rw [Line.rename_comp,SetArithmetic.two_map] at a
  have ord := Force.carry f o
  rw [renOrd] at ord
  exact done (NameChild.ofEntry (k.map f) ord a (Force.carry f i)
    hit.opened.left.pf)

theorem NameClosure.ofNameSet (k : Ground Γ) (o : Pf Γ (ordinalFormula t) d)
    (domain : Pf Γ (rename (two w.names t) GraphKit.NameTests.nameSet) e)
    (room : max d e + 5000 ≤ H := by decide) : NameClosure Γ w := by
  intro m Δ f h p x y _ i j
  have a := Force.carry h domain
  rw [Line.rename_comp,SetArithmetic.two_map] at a
  have ord := Force.carry h o
  rw [renOrd] at ord
  exact pad (NameChild.ofActive (k.map h) ord a i j) (by unfold H at room ⊢; omega)

end Q5Bounds.Frontend.SetProof.Decide
end
