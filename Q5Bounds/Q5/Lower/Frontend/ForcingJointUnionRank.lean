import Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionBase

/-! # The rank clause of raw support for a binary union -/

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

private theorem existsBelow (h : Pf Γ (inLevelF w s) 0) (mem : Pf Γ (.mem v s) 24) :
    Hit Γ (ex (level v.succ 0)) 299 := by
  let p := HF.Formula.mem v s
  have lev := levelExists (t:=v) (pad (extra p h) (by decide)) (get List.mem_cons_self)
  have i := mem.cut lev.pf
  have q := lev.size
  refine ⟨i.enlarge ?_ le_rfl,q⟩
  simp only [price,K,depth]
  omega

private theorem Rise.levelAt (h : Rise Γ u v) (k : Ground Γ)
    (o : Pf Γ (ordinalFormula v) 152) (mem : Pf Γ (.mem v s) 24)
    (hi : Pf Γ (inLevelF w s) 0) (i : Pf Γ (inLevelF w u) 28) :
    Pf Γ (inLevelF w v) (2^100+1024) := by
  cases h with
  | same => exact pad i (by decide)
  | strict m => exact mono k o (existsBelow hi mem) m i
  | equal j =>
    have b : ∀ l, Pf Γ (.eq (two w u l) (two w v l)) 2 :=
      Fin.cases (k.equality.refl w) (Fin.cases (pad j (by decide)) (fun l => l.elim0))
    have r := dep_in (0 : Fin 2) 1
    have a := k.equality.substitute (inLevelF (0 : Fin 2) 1) (r.trans (by decide))
      (two w u) (two w v) b
    rw [renIn,renIn] at a
    exact pad (ap a i) (by omega)

private theorem raiseRow (h : Rise Γ u r) (k : Ground Γ)
    (o : Pf Γ (ordinalFormula r) 152) (mem : Pf Γ (.mem r s) 24)
    (hi : Pf Γ (inLevelF w s) 0) (a : Hit Γ (rank x s u) 24) :
    Pf (.mem w x :: Γ) (inLevelF w r) (2^100+1024) := by
  let p := HF.Formula.mem w x
  have j := (a.under p).atSlot w
  simp only [rename,renIn] at j
  have b := (j.ap (get (d:=0) List.mem_cons_self)).ap (extra p hi)
  exact (h.map (push _ p)).levelAt (k.push p) (extra p o) (extra p mem) (extra p hi) b.pf

private theorem rankJoin (k : Ground Γ) (c₀ : Pf Γ (cover x y z) 256)
    (h : Hit Γ (rank x s u) 24) (j : Hit Γ (rank y s v) 24)
    (l : Rise Γ u r) (a : Rise Γ v r) (mem : Pf Γ (.mem r s) 24)
    (o : Pf Γ (ordinalFormula r) 152) : Goal Γ (ranks z s) (2^100+1088) := by
  let p := HF.Formula.mem 0 z.succ
  let q := inLevelF 0 s.succ
  let Ξ := q :: p :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Ξ := fun _ f =>
    .tail _ (.tail _ (List.mem_map_of_mem f))
  have ox := carry i o
  rw [renOrd] at ox
  have hi : Pf Ξ q 0 := get List.mem_cons_self
  have m : Pf Ξ (.mem r.succ s.succ) 24 := carry i mem
  have h₁ := h.map i
  have h₂ := j.map i
  rw [renRank] at h₁ h₂
  have d : Pf Ξ (cover x.succ y.succ z.succ) 256 := carry i c₀
  have s₀ := coverAt (w:=0) d (get (.tail _ List.mem_cons_self))
  have e := Decide.Graph.casesOr s₀ (small (dep_in 0 r.succ))
    (raiseRow (l.map i) (k.map i) ox m hi h₁)
    (raiseRow (a.map i) (k.map i) ox m hi h₂)
  apply Goal.witness (P:=andF (.mem 0 s.succ) (rank z.succ s.succ 0)) r
  rw [Line.rename_and,renRank]
  exact (done mem).leftRight (done e).imp.imp.all

theorem combineRank (k : Inputs Γ) (c₀ : Pf Γ (cover x y z) 256)
    (o : Pf Γ (ordinalFormula s) 48)
    (h : Hit Γ (ranks x s) 123) (j : Hit Γ (ranks y s) 123) :
    Goal Γ (ranks z s) (2^110+170) := by
  let P := andF (.mem 0 s.succ) (rank x.succ s.succ 0)
  let Q := andF (.mem 0 s.succ.succ) (rank y.succ.succ s.succ.succ 0)
  let i := added P Γ
  have q := j.map i
  rw [ranks,Line.rename_ex,Line.rename_and,renRank] at q
  let a := added Q (P :: Γ.map (rename Fin.succ))
  let b := Force.comp i a
  have l := h.opened.right.map a
  rw [renRank] at l
  have ox := carry b o
  rw [renOrd] at ox
  have d : Pf (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (cover x.succ.succ y.succ.succ z.succ.succ) 256 := carry b c₀
  refine h.elim (e:=2^110+122) ?_
  rw [ranks,Line.rename_ex,Line.rename_and,renRank]
  refine q.elim (e:=2^110+74) ?_
  rw [Line.rename_ex,Line.rename_and,renRank]
  intro size
  let G := (k.map b).ground
  refine chooseBound (u:=1) (v:=0) (k.map b) ox (carry a h.opened.left.pf)
    q.opened.left.pf size ?_
  intro Ξ w r lt rt m ord
  have E : Ground Ξ := ⟨G.equality.weaken w,w _ G.meet,G.levels.weaken w⟩
  exact pad (rankJoin E (d.weaken w) ⟨l.pf.weaken w,l.size⟩
    ⟨q.opened.right.pf.weaken w,q.opened.right.size⟩ lt rt m ord size) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
