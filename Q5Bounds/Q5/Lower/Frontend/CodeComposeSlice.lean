import Q5Bounds.Q5.Lower.Frontend.CodeComposeRaw
import Q5Bounds.Q5.Lower.Frontend.CodeComposeMono

/-! # Level bounds for cuts and reuse of a smaller trigger -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

structure Scope (Γ : List (HF.Formula n)) (t : Fin n) : Prop extends Ground Γ where
  coord : Pf Γ (coordinateF t) 0
  lev : Hit Γ (ex (level t.succ 0)) 296

theorem Scope.map (h : Scope Γ t) (f : Force.extend σ Γ Δ) :
    Scope Δ (σ t) := by
  have k := Force.carry f h.coord
  rw [renCoord] at k
  exact ⟨h.toGround.map f,k,h.lev.shiftExists f⟩

theorem Scope.ord (h : Scope Γ t) : Pf Γ (ordinalFormula t) 48 :=
  ordOfReg (regularAt h.coord)

structure Slice (Γ : List (HF.Formula n)) (x t a : Fin n) : Prop extends Scope Γ t where
  raw : Hit Γ (Compose.raw x) 72
  cut : Hit Γ (cutF x t a) 24

theorem Slice.map (h : Slice Γ x t a) (f : Force.extend σ Γ Δ) :
    Slice Δ (σ x) (σ t) (σ a) :=
  ⟨h.toScope.map f,h.raw.shiftRaw f,h.cut.shiftCut f⟩

theorem Slice.bound (h : Slice Γ x t a) (i : Hit Γ (rank x t b) 24) :
    Pf Γ (bounded a b) 83 := by
  let p := HF.Formula.mem 0 a.succ
  have u := (h.cut.shiftCut (added p Γ)).was (w:=0) (get (u:=p) (d:=0) List.mem_cons_self)
  have f := ((i.fresh.under p).ap u.left.pf).ap u.right.pf
  exact (done f.pf).imp.all (small (boundedDepth ..))

theorem Slice.lower (h : Slice Γ x t a) : Pf Γ (lowerBound a t) 171 := by
  let P := andF (.mem 0 t.succ) (rank x.succ t.succ 0)
  have l := h.raw.ranksAt (regularAt h.coord)
  have z := (h.map (added P Γ)).bound l.opened.right
  have m := lowerOfBound l.opened.left.pf z
  refine l.elim (e:=119) ?_ (small (lowerDepth a t))
  rw [renLower]
  exact done m

theorem Slice.inside (h : Slice Γ x t a) : Pf Γ (inLevelF a t) (2^100+256) :=
  fromLower h.toGround h.ord h.lev h.lower

structure Smaller (Γ : List (HF.Formula n)) (x t a c : Fin n) : Prop extends Slice Γ x t a where
  mem : Pf Γ (.mem c t) 0

theorem Smaller.map (h : Smaller Γ x t a c) (f : Force.extend σ Γ Δ) :
    Smaller Δ (σ x) (σ t) (σ a) (σ c) :=
  ⟨h.toSlice.map f,Force.carry f h.mem⟩

theorem Smaller.liftCut (h : Smaller Γ x t a c) (i : Hit Γ (cutF a c b) 24) :
    Pf Γ (cutF x c b) (2^100+1200) := by
  let p := HF.Formula.mem 0 b.succ
  let q := belongs 0 x.succ c.succ
  have j := i.fresh.left.start
  have r := (h.cut.shiftCut (added p Γ)).was j.left.pf
  have u := (done r.left.pf).leftRight (done j.right.pf)
  have z : Hit (q :: Γ.map (rename Fin.succ)) q 0 := by
    have e := dep_in 0 c.succ
    exact ⟨get List.mem_cons_self,by simp only [q,belongs,depth_and,depth]; omega⟩
  have s := h.map (added q Γ)
  have w := mono s.toGround s.ord s.lev s.mem z.right.pf
  have l := s.cut.put (pad z.left.pf (by decide : 24 ≤ 2^100+1024)) w
  have k := i.shiftCut (added q Γ)
  have d := k.put l (pad z.right.pf (by decide : 24 ≤ 2^100+1049))
  exact pad ((u.imp.leftRight (done d).imp).all (small (dep_cut x c b))) (by decide)

theorem Smaller.trigger (h : Smaller Γ x t a c) (i : Pf Γ (test g a c r) 0) :
    Pf Γ (test g x c r) (2^100+1284) := by
  let P := andF (cutF a.succ c.succ 0) (tripleF g.succ c.succ r.succ 0)
  have z := Hit.mk i (small (depthTest ..))
  have w := (h.map (added P Γ)).liftCut z.opened.left
  refine z.elim (e:=2^100+1236) ?_ (small (depthTest g x c r))
  rw [renTest]
  apply Goal.witness (P:=andF (cutF x.succ.succ c.succ.succ 0)
    (tripleF g.succ.succ c.succ.succ r.succ.succ 0)) 0
  rw [Line.rename_and,renCut,renTriple]
  exact (done w).leftRight (done z.opened.right.pf)

end Q5Bounds.Frontend.SetProof.Order.Compose
end
