import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportBase

/-! # Mixed row indices inherit the common bound for images -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

private theorem indexAt (h : Hit Γ (idx y τ j) d) (r : Pf Γ (hasF y τ i x a) 144) :
    Pf Γ (.mem i j) (max (d+6) 144+1) := by
  have q := ((h.atSlot i).atSlot x).atSlot a
  exact (q.ap r).pf

private theorem indexOfGuard (E : EqEnv Γ)
    (z : Guard Γ B D η e w p y τ i x a b 144) (common : Covers Γ true B D η e θ β)
    (eq : Pf Γ (.eq θ τ) 2048) (iy : Pf Γ (.eq j i) 2048) :
    Pf Γ (.mem j β) (2^234+3000) := by
  let P := HF.Formula.mem η θ
  have late := ap (E.mem (E.refl η) (E.symm eq)) z.later
  have raw : Hit (P :: Γ) (idx y θ β) (2^234) := common (Joint.push Γ P) p y
    (get List.mem_cons_self) (extra P z.selector) (extra P z.image) (extra P z.linked)
  have moved := raw.pf.inlineProof late
  have t : ∀ l, Pf Γ (.eq (three y θ β l) (three y τ β l)) 2048 :=
    Fin.cases (pad (E.refl y) (by decide)) (Fin.cases eq
      (Fin.cases (pad (E.refl β) (by decide)) (fun l => l.elim0)))
  have sz : depth (idx (0 : Fin 3) 1 2) ≤ 100 := supportSize true ..
  have u := E.substitute (idx (0 : Fin 3) 1 2) (sz.trans (by decide))
    (three y θ β) (three y τ β) t
  rw [renIdx,renIdx] at u
  have v : Hit Γ (idx y τ β) (2^234+2100) :=
    ⟨pad (ap u moved) (by omega),Order.Compose.small (supportSize true y τ β)⟩
  exact pad (ap (E.mem (E.symm iy) (E.refl β)) (indexAt v z.source)) (by decide)

private theorem sameIndex (E : EqEnv Γ)
    (z : Guard Γ B D η e w p y τ i x a b 144) (common : Covers Γ true B D η e θ β)
    (q : Pf Γ (rowF w θ j x' a') 24) :
    Pf Γ (.mem j β) (2^234+3192) := by
  refine openRow (Q:=.mem j β) (e:=2^234+3096) q (of_decide_eq_true rfl) ?_
  intro m Δ f u _ _ t
  have g := z.map u
  refine openRow (Q:=.mem (f j) (f β)) (e:=2^234+3000) g.target (of_decide_eq_true rfl) ?_
  intro v Ξ l k _ _ r
  have h := Force.comp u k
  have D := E.map h
  have ⟨eq,iy,_⟩ := (t.map k).compare r D
  exact indexOfGuard D (z.map h) (common.map h) eq iy

private theorem reclaimIndex (E : EqEnv Γ) (z : Pf Γ (fresh B D η e w) 0)
    (q : Pf Γ (rowF w θ j x a) 24) (c : Covers Γ true B D η e θ β) :
    Pf Γ (.mem j β) (2^234+3192+339) := by
  refine withFresh (d:=2^234+3192) z (of_decide_eq_true rfl) ?_
  intro m Δ f u _ _ _ _ _ _ _ g
  have v := carry u q
  rw [renRow] at v
  exact sameIndex (E.map u) g (c.map u) v

private theorem headIndex (ord : Pf Γ (ordinalFormula β) 152)
    (old : Hit Γ (idx H θ α) 24) (prev : Pf Γ (.mem α β) 24)
    (v : Pf Γ (.mem w H) 0) (q : Pf Γ (rowF w θ j x a) 24) :
    Pf Γ (.mem j β) 182 := by
  have row : Pf Γ (hasF H θ j x a) 60 := by
    refine Goal.witness (P:=andF (.mem 0 H.succ) (rowF 0 θ.succ j.succ x.succ a.succ))
      (d:=48) w ?_ (of_decide_eq_true rfl)
    rw [Line.rename_and,renRow]
    exact (done v).leftRight (done q)
  exact Order.Compose.trans ord prev (indexAt old (pad row (by decide)))

theorem mixedIndex (E : EqEnv Γ) (ord : Pf Γ (ordinalFormula β) 152)
    (old : Hit Γ (idx H θ α) 24) (prev : Pf Γ (.mem α β) 24)
    (mix : Pf Γ (spec M V H B D η e) 0) (c : Covers Γ true B D η e θ β)
    (r : Pf Γ (hasF M θ j x a) 0) : Pf Γ (.mem j β) (2^235) := by
  let P := andF (.mem 0 M.succ) (rowF 0 θ.succ j.succ x.succ a.succ)
  let A := HF.Formula.mem 0 H.succ
  let R := fresh B.succ D.succ η.succ e.succ 0
  have h : Hit Γ (ex P) 0 := ⟨r,of_decide_eq_true rfl⟩
  let i := added P Γ
  have u := carry i mix
  have o := carry i ord
  have t := old.map i
  rw [specMap] at u
  rw [renOrd] at o
  rw [renIdx] at t
  have v := h.opened.right.pf
  have z := read u h.opened.left.pf
  have y := headIndex (extra A o) (t.under A) (extra A (carry i prev))
    (w:=0) (get List.mem_cons_self) (extra A v)
  have k := Joint.push (P :: Γ.map (rename Fin.succ)) R
  have g := Force.comp i k
  have l := reclaimIndex (E.map g) (w:=0) (get (u:=R) List.mem_cons_self)
    (extra R v) (c.map g)
  have q := Decide.Graph.casesOr z (of_decide_eq_true rfl) y l
  exact pad (h.elim (p:=.mem j β) (done q) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
