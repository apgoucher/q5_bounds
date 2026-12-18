import Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionRank

/-! # The index clause and rawness of the union -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Q5Bounds.Choice.SetForcing.Term (hasF rowF)
variable {i j : Fin n}

private theorem Rise.index (h : Rise Γ u v) (k : EqEnv Γ)
    (o : Pf Γ (ordinalFormula v) 152) (m : Pf Γ (.mem i u) 61) :
    Pf Γ (.mem i v) 182 := by
  cases h with
  | same => exact pad m (by decide)
  | strict t => exact trans o t m
  | equal t => exact pad (k.move t (pad m (by decide))) (by decide)

private theorem indexRow (h : Rise Γ u r) (k : EqEnv Γ)
    (o : Pf Γ (ordinalFormula r) 152) (b : Hit Γ ((hasF x s i t j).imp (.mem i u)) 30)
    (row : Pf Γ (rowF w s i t j) 24) : Pf (.mem w x :: Γ) (.mem i r) 182 := by
  let p := HF.Formula.mem w x
  have q : Goal (p :: Γ) (hasF x s i t j) 60 := by
    apply Goal.witness (P:=andF (.mem 0 x.succ) (rowF 0 s.succ i.succ t.succ j.succ)) w
    rw [Line.rename_and,renRow]
    exact (done (get (u:=p) (d:=0) (Γ:=p :: Γ) List.mem_cons_self)).leftRight (done (extra p row))
  exact (h.map (push _ p)).index (k.push p) (extra p o) ((b.under p).ap (q b.assume.size)).pf

private theorem indexAt (k : EqEnv Γ) (c₀ : Pf Γ (cover x y z) 256)
    (h : Hit Γ ((hasF x s i t j).imp (.mem i u)) 30)
    (b : Hit Γ ((hasF y s i t j).imp (.mem i v)) 30)
    (l : Rise Γ u r) (a : Rise Γ v r) (o : Pf Γ (ordinalFormula r) 152)
    (w₀ : Hit Γ (hasF z s i t j) 0) : Pf Γ (.mem i r) 327 := by
  let P := andF (.mem 0 z.succ) (rowF 0 s.succ i.succ t.succ j.succ)
  have f := added P Γ
  have co : Pf (P :: Γ.map (rename Fin.succ)) (cover x.succ y.succ z.succ) 256 := carry f c₀
  have c := coverAt (w:=0) co w₀.opened.left.pf
  have ox := carry f o
  rw [renOrd] at ox
  have h₁ := h.map f
  have h₂ := b.map f
  rw [rename,renHas,rename] at h₁ h₂
  have d := Decide.Graph.casesOr c (R:=.mem i.succ r.succ) (of_decide_eq_true rfl)
    (indexRow (w:=0) (l.map f) (k.map f) ox h₁ w₀.opened.right.pf)
    (indexRow (w:=0) (a.map f) (k.map f) ox h₂ w₀.opened.right.pf)
  exact w₀.elim (p:=.mem i r) (e:=279) (done d) (of_decide_eq_true rfl)

private theorem indexJoin (k : Ground Γ) (c₀ : Pf Γ (cover x y z) 256)
    (h : Hit Γ (idx x s u) 24) (j : Hit Γ (idx y s v) 24)
    (l : Rise Γ u r) (a : Rise Γ v r) (mem : Pf Γ (.mem r s) 24)
    (o : Pf Γ (ordinalFormula r) 152) : Goal Γ (indices z s) 377 := by
  let p := hasF z.succ.succ.succ s.succ.succ.succ 2 1 0
  let Γ₁ := Γ.map (rename Fin.succ)
  let Γ₂ := Γ₁.map (rename Fin.succ)
  let Ξ := p :: Γ₂.map (rename Fin.succ)
  let f := Force.comp (Force.comp (up Γ) (up Γ₁)) (added p Γ₂)
  have ox := carry f o
  rw [renOrd] at ox
  have h₁ := h.fresh.fresh.fresh.under p
  have h₂ := j.fresh.fresh.fresh.under p
  have d : Pf Ξ (cover x.succ.succ.succ y.succ.succ.succ z.succ.succ.succ) 256 := carry f c₀
  have e := indexAt (s:=s.succ.succ.succ) (i:=2) (t:=1) (j:=0)
    (u:=u.succ.succ.succ) (v:=v.succ.succ.succ) (k.equality.map f) d h₁ h₂
    (l.map f) (a.map f) ox ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  apply Goal.witness (P:=andF (.mem 0 s.succ) (idx z.succ s.succ 0)) r
  rw [Line.rename_and,renIdx]
  exact (done mem).leftRight (done e).imp.all.all.all

theorem combineIndex (k : Inputs Γ) (c₀ : Pf Γ (cover x y z) 256)
    (o : Pf Γ (ordinalFormula s) 48)
    (h : Hit Γ (indices x s) 123) (j : Hit Γ (indices y s) 123) :
    Goal Γ (indices z s) (2^110+170) := by
  let P := andF (.mem 0 s.succ) (idx x.succ s.succ 0)
  let Q := andF (.mem 0 s.succ.succ) (idx y.succ.succ s.succ.succ 0)
  let i := added P Γ
  have q := j.map i
  rw [indices,Line.rename_ex,Line.rename_and,renIdx] at q
  let a := added Q (P :: Γ.map (rename Fin.succ))
  let b := Force.comp i a
  have l := h.opened.right.map a
  rw [renIdx] at l
  have ox := carry b o
  rw [renOrd] at ox
  have d : Pf (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (cover x.succ.succ y.succ.succ z.succ.succ) 256 := carry b c₀
  refine h.elim (e:=2^110+122) ?_
  rw [indices,Line.rename_ex,Line.rename_and,renIdx]
  refine q.elim (e:=2^110+74) ?_
  rw [Line.rename_ex,Line.rename_and,renIdx]
  intro size
  let G := (k.map b).ground
  refine chooseBound (u:=1) (v:=0) (k.map b) ox (carry a h.opened.left.pf)
    q.opened.left.pf size ?_
  intro Ξ w r lt rt m ord
  have E : Ground Ξ := ⟨G.equality.weaken w,w _ G.meet,G.levels.weaken w⟩
  exact pad (indexJoin E (d.weaken w) ⟨l.pf.weaken w,l.size⟩
    ⟨q.opened.right.pf.weaken w,q.opened.right.size⟩ lt rt m ord size) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
