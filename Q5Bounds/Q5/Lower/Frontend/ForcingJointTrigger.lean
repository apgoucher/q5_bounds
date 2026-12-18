import Q5Bounds.Q5.Lower.Frontend.ForcingJointSub

/-! # A test against a union gives a test against each constituent -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

open private introduceTest from Q5Bounds.Q5.Lower.Frontend.CodeComposeTrigger

theorem historyRow (h : Pf Γ (history g s) 0)
    (i : Pf Γ (.mem t s) 0) (r a : Fin n) :
    Hit Γ (equation g t r a) 7 := by
  have k : Hit Γ (.all (.imp (.mem 0 s.succ) (rows g.succ 0))) 0 :=
    ⟨h,small (histDepth g s)⟩
  have c := k.atSlot t
  rw [rename,renRows] at c
  have j := (c.ap i).atSlot r
  rw [rename,renEquation] at j
  have z := j.atSlot a
  rw [renEquation] at z
  exact z

theorem triggerAt (k : Scope Γ t) (hist : Pf Γ (history g s) 0)
    (lt : Pf Γ (.mem t s) 0) (rawx : Hit Γ (raw x) 72)
    (inc : Pf Γ (sub x y) 256) (a₀ : Pf Γ (cutF x t a) 0)
    (b₀ : Hit Γ (cutF y t b) 24) (act : Pf Γ (tripleF g t r b) 24) :
    Pf Γ (test g x t r) (2^120+124) := by
  have cut : Hit Γ (cutF x t a) 24 := ⟨pad a₀ (by decide),small (dep_cut ..)⟩
  have h : Slice Γ x t a := ⟨k,rawx,cut⟩
  have z := (historyRow hist lt r b).left.ap act
  have p := shrink (z.pad (by decide)).pf (cutSub inc cut b₀)
    (pad h.inside (by decide))
  exact pad (introduceTest a₀ ((historyRow hist lt r a).right.ap p).pf) (by decide)

private theorem useCut (k : Scope Γ t) (hist : Pf Γ (history g s) 0)
    (lt : Pf Γ (.mem t s) 0) (rawx : Hit Γ (raw x) 72)
    (inc : Pf Γ (sub x y) 256) (a₀ : Pf Γ (cutF x t a) 0)
    (act : Hit Γ (test g y t r) 0) : Pf Γ (test g x t r) (2^120+172) := by
  let P := andF (cutF y.succ t.succ 0) (tripleF g.succ t.succ r.succ 0)
  have j := added P Γ
  have u := Force.carry j hist
  have v := Force.carry j a₀
  rw [renameHistory] at u
  rw [renCut] at v
  have l := triggerAt (k.map j) u (Force.carry j lt) (rawx.shiftRaw j)
    (y:=y.succ) (Force.carry j inc) v act.opened.left act.opened.right.pf
  refine act.elim (e:=2^120+124) ?_ (small (depthTest ..))
  rw [renTest]
  exact done l

/-- The upper bound witness w can be independent of both row sets.
In particular d need not yet have a diagonal step at the later stage. -/
theorem trigger (k : Ground Γ) (hist : Pf Γ (history g s) 0)
    (upper : Pf Γ (inLevelF w s) 24) (lt : Pf Γ (.mem t s) 0)
    (coord : Pf Γ (coordinateF t) 0) (rawx : Hit Γ (raw x) 72)
    (inc : Pf Γ (sub x y) 256) (act : Pf Γ (test g y t r) 0) :
    Pf Γ (test g x t r) (2^144+48) := by
  let P := cutF x.succ t.succ 0
  have j := added P Γ
  have h : Scope Γ t := ⟨k,coord,levelExists upper lt⟩
  have m := Force.carry j hist
  have n₀ := Force.carry j act
  rw [renameHistory] at m
  rw [renTest] at n₀
  have c : Hit Γ (ex P) (2^144) :=
    ⟨cut k upper lt coord x,by rw [depth_ex]; have a : depth P ≤ 70 := dep_cut ..; omega⟩
  have l := useCut (h.map j) m (Force.carry j lt) (rawx.shiftRaw j)
    (y:=y.succ) (Force.carry j inc) c.opened.pf ⟨n₀,small (depthTest ..)⟩
  apply pad (d:=max (2^144) (2^120+172)+48) _ (by decide)
  refine c.elim (e:=2^120+172) ?_ (small (depthTest ..))
  rw [renTest]
  exact done l

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
