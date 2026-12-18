import Q5Bounds.Q5.Lower.Frontend.CodeInputCongruence
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralQuotient
import Q5Bounds.Q5.Lower.Frontend.CodePositiveMatrix

/-! # Extensionality and equality at arbitrary hereditary terms

Build the two columns of matching children once, before opening
the verifier matrix. All five closed laws then move to larger
scopes using one lift per binder. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Equality
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Root (Num zero succ plus times)
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open ForcedFinish
open Line (read)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open CodeInduction.Quot
open Link.Accept.Natural (same)
open private CodeInduction.Quot.columns CodeInduction.Quot.Input.introAll
  from Q5Bounds.Q5.Lower.Frontend.CodeQuotient

abbrev extF := PureZFCore.sentence .extensionality

section
open CodeInduction.Quot.Input (add pairsAdd)
private abbrev scope := .raw :: .raw :: base
private abbrev x : CodeInduction.Quot.R scope := .there .here
private abbrev y : CodeInduction.Quot.R scope := .here
private abbrev inside := same (nm x) (nm y) :: add (add start)

private theorem atNames : Deduction inside (nameEquality (nm x) (nm y)) 16000 14012 := by
  have p : Compose.Pairs inside 131 := (pairsAdd (pairsAdd Positive.NumeralSet.pairsStart)).weaken _
  have diag := Diagonal.reflexive .here (by decide) (by decide +kernel)
    ((Compose.liftPairs .raw p).enlarge le_rfl (by decide))
  obtain ⟨l,r⟩ := CodeInduction.Quot.columns (Γ:=inside) (x:=x) (y:=y) (by decide)
    (by decide +kernel) ((Deduction.hyp (.there (.there .here))).enlarge (show 0 ≤ 16000 by decide) le_rfl)
    ((Deduction.hyp (.there .here)).enlarge (show 0 ≤ 16000 by decide) le_rfl) diag
    ((Deduction.hyp .here).enlarge (show 0 ≤ 16000 by decide) le_rfl)
  have m := Merge.byColumns x y (p.enlarge le_rfl (by decide)) (by decide) (by decide +kernel)
  rw [Move.eqAt]
  exact ((m.mp l).mp r).enlarge (by decide) (by decide)

theorem extensionality : Deduction start (read extF Fin.elim0) 16000 14017 := by
  rw [Line.read_ambient]
  have t := CodeInduction.Quot.Input.introAll
    (CodeInduction.Quot.Input.introAll atNames.intro)
  exact t.enlarge (by decide +kernel) le_rfl

end

structure Laws (Γ : Assumptions F) (k d : Nat) : Prop where
  room : 16000 ≤ k
  refl : Deduction Γ (read Order.eqRefl Fin.elim0) k d
  symm : Deduction Γ (read Order.eqSymm Fin.elim0) k d
  trans : Deduction Γ (read Order.eqTrans Fin.elim0) k d
  mem : Deduction Γ (read Order.eqMem Fin.elim0) k d
  ext : Deduction Γ (read extF Fin.elim0) k d

theorem startLaws : Laws start 16000 14150 :=
  ⟨le_rfl,Order.Input.eqReflAtSetup,Order.Input.eqSymmAtSetup,
    Order.Input.eqTransAtSetup,Order.Input.eqMemAtSetup,
    extensionality.enlarge le_rfl (by decide)⟩

private theorem liftClosed (s : Kind) {p : HF.Formula 0}
    (h : Deduction Γ (read p Fin.elim0) k d) :
    Deduction (liftHyps s Γ) (read p Fin.elim0) k (d+1) := by
  have a := h.lift s
  rw [Line.read_ambient,Link.Accept.Natural.shift] at a
  rw [Line.read_ambient]
  have e : (fun i : Fin 0 => (Fin.elim0 i : Raw F).weakenFree s) =
      (Fin.elim0 : Fin 0 → Raw (s :: F)) := funext (fun i => i.elim0)
  rw [e] at a
  exact a

theorem Laws.lift (h : Laws Γ k d) (s : Kind) : Laws (liftHyps s Γ) k (d+1) :=
  ⟨h.room,liftClosed s h.refl,liftClosed s h.symm,liftClosed s h.trans,
    liftClosed s h.mem,liftClosed s h.ext⟩

theorem Laws.weaken (h : Laws Γ k d) (p : Form F) : Laws (p :: Γ) k (d+1) :=
  ⟨h.room,h.refl.weaken p,h.symm.weaken p,h.trans.weaken p,h.mem.weaken p,h.ext.weaken p⟩

theorem Laws.enlarge {r e : Nat} (h : Laws Γ k d) (kr : k ≤ r) (de : d ≤ e) : Laws Γ r e :=
  ⟨h.room.trans kr,h.refl.enlarge kr de,h.symm.enlarge kr de,h.trans.enlarge kr de,
    h.mem.enlarge kr de,h.ext.enlarge kr de⟩

private theorem atExtension (B : Ctx) :
    Laws (Telescope.extend start B) 16000 (14150+B.length) := by
  induction B with
  | nil => exact startLaws
  | cons s B ih => exact ih.lift s

private theorem atPrefix (h : Laws Γ k d) (extra : Assumptions F) :
    Laws (extra ++ Γ) k (d+extra.length) := by
  induction extra with
  | nil => exact h
  | cons p _ ih => exact ih.weaken p

theorem inBranch (B : Ctx) (extra : Assumptions (B ++ base)) (small : B.length ≤ 15)
    (short : extra.length ≤ 13) :
    Laws (extra ++ Telescope.extend start B) 16000 14178 :=
  (atPrefix (atExtension B) extra).enlarge le_rfl (by omega)

private theorem specialize {n : Nat} {p : HF.Formula (n+1)} {ρ : Fin n → Raw F}
    {x : Raw F} {e : Nat} (h : Laws Γ k d) (small : GraphKit.depth (.all p) ≤ 256)
    (u : Deduction Γ (read (.all p) ρ) k e) (v : Deduction Γ (guard x) k d) :
    Deduction Γ (read p (Fin.cases x ρ)) k (max e d + 2) :=
  Line.CheckChild.applyAll (by have := h.room; omega) u v

variable {x y z w : Raw F}

theorem Laws.identity (h : Laws Γ k d) (a : Deduction Γ (guard x) k d) :
    Deduction Γ (nameEquality x x) k (d+2) := by
  have u := specialize h (by decide) h.refl a
  rw [Line.read_ambient] at u
  exact u.enlarge le_rfl (by omega)

theorem Laws.reverse (h : Laws Γ k d)
    (a : Deduction Γ (guard x) k d) (b : Deduction Γ (guard y) k d) :
    Deduction Γ ((nameEquality x y).imp (nameEquality y x)) k (d+4) := by
  have u := specialize h (by decide) h.symm a
  have v := specialize h (by decide) u b
  rw [Line.read_ambient] at v
  exact v.enlarge le_rfl (by omega)

theorem Laws.chain (h : Laws Γ k d)
    (a : Deduction Γ (guard x) k d) (b : Deduction Γ (guard y) k d)
    (c : Deduction Γ (guard z) k d) :
    Deduction Γ ((nameEquality x y).imp ((nameEquality y z).imp (nameEquality x z))) k (d+6) := by
  have u := specialize h (by decide) h.trans a
  have v := specialize h (by decide) u b
  have t := specialize h (by decide) v c
  rw [Line.read_ambient] at t
  exact t.enlarge le_rfl (by omega)

theorem Laws.changeMember (h : Laws Γ k d)
    (a : Deduction Γ (guard x) k d) (b : Deduction Γ (guard y) k d)
    (c : Deduction Γ (guard z) k d) (e : Deduction Γ (guard w) k d) :
    Deduction Γ ((nameEquality x y).imp ((nameEquality z w).imp
      ((quotientMember x z).imp (quotientMember y w)))) k (d+8) := by
  have u := specialize h (by decide) h.mem a
  have v := specialize h (by decide) u b
  have t := specialize h (by decide) v c
  have s := specialize h (by decide) t e
  rw [Line.read_ambient] at s
  exact s.enlarge le_rfl (by omega)

theorem Laws.extensional (h : Laws Γ k d)
    (a : Deduction Γ (guard x) k d) (b : Deduction Γ (guard y) k d) :
    Deduction Γ ((same x y).imp (nameEquality x y)) k (d+4) := by
  have u := specialize h (by decide) h.ext a
  have v := specialize h (by decide) u b
  rw [Line.read_ambient] at v
  exact v.enlarge le_rfl (by omega)

theorem Laws.matched (h : Laws Γ k d) (low : 3 ≤ d) {i : Variable F Kind.num}
    (s : Slot Γ x i) : Deduction Γ (nameEquality x (name i)) k (d+2) := by
  have enough : 32 ≤ k := (by decide : 32 ≤ 16000).trans h.room
  rcases s.matchName with rfl | e
  · exact h.identity (s.numeric.enlarge enough low)
  · exact e.enlarge enough (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Equality
end
