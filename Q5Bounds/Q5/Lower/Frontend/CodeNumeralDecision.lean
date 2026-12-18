import Q5Bounds.Q5.Lower.Frontend.CodeNumeralGround
import Q5Bounds.Q5.Lower.Frontend.CodeNumericCases

/-! # Inductiveness of the checked family -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q b X : Fin n} {f : Fin n → Fin m}

open Numericity (CheckRules)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
attribute [local irreducible] checkAt

structure FamilyRules (Γ : List (HF.Formula n)) (w : Site n) (U X : Fin n) : Prop where
  ground : GroundNaturals Γ
  checks : CheckRules Γ w
  nums : Pf Γ (numbers X) 48
  check : Pf Γ (checkAt U X) 48

namespace FamilyRules

theorem map (r : FamilyRules Γ w U X) (i : Force.extend f Γ Δ) :
    FamilyRules Δ (w.map f) (f U) (f X) :=
  ⟨r.ground.map i,r.checks.map i,carryNumbers i r.nums,carryCheck i r.check⟩

def Receiver (Γ : List (HF.Formula n)) (w : Site n) (p U a : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z, Pf Δ (named (w.map f) z) 512 → Pf Δ (child (w.map f) (f p) z (f U)) 512 →
      Pf Δ (checkAt z (f a)) 512 → Pf Δ .bot d

theorem Receiver.map (h : Receiver Γ w p U a d) (i : Force.extend f Γ Δ) :
    Receiver Δ (w.map f) (f p) (f U) (f a) d :=
  fun j => h (comp i j)

private theorem send (r : FamilyRules Γ w U X)
    (v : Pf Γ (valid w p) 512) (n : Pf Γ (number a) 500)
    (h : Receiver Γ w p U a d) (ck : Pf Γ (checkAt z a) 512) :
    Pf Γ .bot (max d J+6) := by
  have m := ap (testNumber r.nums a).2 n
  have live : Pf Γ (named w z) J := r.checks.live (sameContext Γ) a z (pad n (by decide)) ck
  have act : Pf Γ (child w p z U) J :=
    r.checks.realise (sameContext Γ) p U X a z v (pad r.check (by decide))
      (pad m (by decide)) ck
  let c := child w p z U
  let l := named w z
  have i := comp (addContext Γ c) (addContext (c :: Γ) l)
  have u : Pf (l :: c :: Γ) l 512 := get List.mem_cons_self
  have b : Pf (l :: c :: Γ) c 512 := get (.tail _ List.mem_cons_self)
  have bad := h i z u b (Order.extra l (Order.extra c ck))
  have t : Pf (c :: Γ) .bot (max d J+3) := by
    apply ((Order.extra c live).cut bad).enlarge _ (by omega)
    simp only [price,depth,named,K]; omega
  apply (act.cut t).enlarge _ (by omega)
  have m := Atoms.EqLogic.activeDepth w p z U
  change max (max K (price ((Atoms.EqLogic.active w p z U).imp .bot))) K ≤ K
  simp only [price,depth,K]; omega

private theorem give (r : FamilyRules Γ w U X)
    (v : Pf Γ (valid w p) 512) (na : Pf Γ (number a) 500)
    (h : Receiver Γ w p U a d) : Pf Γ .bot (max d J+54) := by
  have e := r.checks.total (sameContext Γ) a (pad na (by decide))
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=checkAt 0 a.succ)
  have n' := carry i na
  rw [Line.rename_number] at n'
  have b := (r.map i).send (z:=0) (carryValid i v) n' (h.map i) (get List.mem_cons_self)
  apply pad (e.exE (q:=.bot) b ?_ (of_decide_eq_true rfl)) (by omega)
  have s := checkDepth 0 a.succ
  rw [price,depth_ex]; unfold K; omega

private theorem request (r : FamilyRules Γ w U X)
    (v : Pf Γ (valid w p) 512) (na : Pf Γ (number a) 600)
    (h : Receiver Γ w p U a d) : Pf Γ .bot (max d J+57) := by
  have i := addContext Γ (number a)
  have b := (r.map i).give (carryValid i v) (get List.mem_cons_self) (h.map i)
  exact (na.cut b).enlarge (max_le (max_le le_rfl (of_decide_eq_true rfl)) le_rfl)
    (by unfold J; omega)

theorem zero (r : FamilyRules Γ w U X) : Initial Γ w U := by
  intro m Δ f d i q v k
  have s := r.map i
  have e := NumberCases.obtainZero s.ground.seed
  have j := Atoms.Mem.bind (Γ:=Δ) (a:=empty 0)
  have t := s.map j
  have l : Pf (empty 0 :: Δ.map (rename Fin.succ)) (empty 0) 24 := get List.mem_cons_self
  have u := t.ground.isZeroNumber l
  refine pad (e.exE (q:=.bot) (t.request (d:=d) (carryValid j v) (pad u (by decide)) ?_)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by unfold J H; omega)
  intro n Θ g a z live act ck
  have E := (t.ground.map a).eq
  have h : Pf Θ (empty (g 0)) 24 := carry a l
  exact k (comp j a) z live act (emptyCheck (children E _) ck (pad h (by decide)))

/-- The continuation of the successor branch keeps the original child y. -/
def NextBody (Γ : List (HF.Formula n)) (w : Site n) (t U y : Fin n) (d : Nat) :=
  ∀ {j : Nat} {Λ : List (HF.Formula j)} {g : Fin n → Fin j}, Force.extend g Γ Λ →
    ∀ z, Pf Λ (named (w.map g) z) 512 → Pf Λ (child (w.map g) (g t) z (g U)) 512 →
      Extension Λ (w.map g) (g y) z → Pf Λ .bot d

theorem NextBody.map (k : NextBody Γ w t U y d) (i : Force.extend f Γ Δ) :
    NextBody Δ (w.map f) (f t) (f U) (f y) d := fun j => k (comp i j)

private theorem fromNumber (r : FamilyRules Γ w U X)
    (v : Pf Γ (valid w t) 512) (na : Pf Γ (number a) 512)
    (cy : Pf Γ (checkAt y a) 512) (k : NextBody Γ w t U y d) :
    Pf Γ .bot (max d J+105) := by
  have e := NumberCases.obtainSucc r.ground.seed na
  let P := successor a.succ 0
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have t' := r.map i
  have l : Pf (P :: Γ.map (rename Fin.succ)) P 24 := get List.mem_cons_self
  have n' := carry i na
  rw [Line.rename_number] at n'
  have b := t'.ground.isSuccNumber n' l
  refine pad (e.exE (q:=.bot) (t'.request (d:=d) (carryValid i v) b ?_)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by unfold J; omega)
  intro j Λ g i' z live act ck
  have D := t'.checks.map i'
  have h : Children Λ ((w.map Fin.succ).map g) := children D.eq _
  exact k (comp i i') z live act (extension D.eq D.data h D.realise D.unique
    (carryCheck i' (carryCheck i cy)) ck (pad (carrySucc i' l) (by decide)))

theorem step (r : FamilyRules Γ w U X) : Next Γ w U := by
  intro m Δ f d i t y v act k
  have s := r.map i
  have u := children s.ground.eq (w.map f) (sameContext Δ) t (f U) (f X) y v
    (pad s.check (by decide)) act
  let P := andF (HF.Formula.mem 0 (f X).succ) (checkAt y.succ 0)
  have j := Atoms.Mem.bind (Γ:=Δ) (a:=P)
  have l : Pf (P :: Δ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have pr : price P ≤ K := by
    have cap := checkDepth y.succ 0
    simp only [price,P,depth_and,depth,K]; omega
  have t' := s.map j
  have n' := ap (testNumber t'.nums 0).1 (l.left pr)
  have h : NextBody Δ (w.map f) t (f U) y d := k
  have b := t'.fromNumber (carryValid j v) (pad n' (by decide)) (pad (l.right pr) (by decide))
    (h.map j)
  exact pad (u.exE (q:=.bot) b (childPrice y (f X)) (of_decide_eq_true rfl))
    (by unfold J H; omega)

end FamilyRules

end Q5Bounds.Frontend.SetProof.Decide
end
