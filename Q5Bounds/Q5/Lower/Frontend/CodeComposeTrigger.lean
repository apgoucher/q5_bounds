import Q5Bounds.Q5.Lower.Frontend.CodeComposeStep

/-! # Transferring the trigger through the intermediate cut -/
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

private theorem introduceTest (c : Pf Γ (cutF y t b) 0) (u : Pf Γ (tripleF g t r b) d) :
    Pf Γ (test g y t r) (d+36) := by
  have k : Goal Γ (test g y t r) (d+36) := by
    refine Goal.witness (P:=andF (cutF y.succ t.succ 0)
      (tripleF g.succ t.succ r.succ 0)) (d:=d+24) b ?_
    rw [Line.rename_and,renCut,renTriple]
    exact ((done c).leftRight (done u)).raise (by omega)
  exact k (small (depthTest ..))

theorem At.activate (h : At Γ g s x y t) (l : Restriction)
    (c : Pf Γ (cutF x t a) 24) (t₀ : Pf Γ (tripleF g t r a) 24)
    (b₀ : Pf Γ (cutF y t b) 0) : Pf Γ (test g y t r) (2^180+270) := by
  have ra := ap (h.row r a).left.pf t₀
  have ab := l.lower h.toGround h.reg h.xy h.yy h.earlier h.coord c b₀
  have aa := stepSelf ab
  have rb := (((h.chainAt r a b).ap ra).ap aa).ap ab
  have t₁ := ap (h.row r b).right.pf rb.pf
  exact pad (introduceTest b₀ t₁) (by decide)

private theorem At.middle (h : At Γ g s x y t) (l : Restriction)
    (c : Pf Γ (cutF x t a) 24) (t₀ : Pf Γ (tripleF g t r a) 24) :
    Pf Γ (test g y t r) (2^180+318) := by
  let P := cutF y.succ t.succ 0
  have u := l.cut h.toGround (unpack h.xy).left.pf h.earlier h.coord y
  have v : Hit Γ (ex P) (2^144) :=
    ⟨u,by rw [depth_ex]; have z : depth P ≤ 70 := dep_cut ..; omega⟩
  have f := Force.carry (added P Γ) c
  have j := Force.carry (added P Γ) t₀
  rw [renCut] at f
  rw [renTriple] at j
  have m := (h.next P).activate l f j (get (u:=P) List.mem_cons_self)
  refine v.elim (p:=test g y t r) (e:=2^180+270) ?_ (small (depthTest ..))
  rw [renTest]
  exact done m

theorem At.transfer (h : At Γ g s x y t) (l : Restriction)
    (i : Pf Γ (test g x t r) 0) : Pf Γ (test g y t r) (2^180+366) := by
  let P := andF (cutF x.succ t.succ 0) (tripleF g.succ t.succ r.succ 0)
  have v : Hit Γ (ex P) 0 := ⟨i,small (depthTest ..)⟩
  have w : Hit (P :: Γ.map (rename Fin.succ)) P 0 := by
    have a := v.size
    rw [depth_ex] at a
    exact ⟨get List.mem_cons_self,by omega⟩
  have m := (h.next P).middle l w.left.pf w.right.pf
  refine v.elim (p:=test g y t r) (e:=2^180+318) ?_ (small (depthTest ..))
  rw [renTest]
  exact done m

theorem Data.result (h : Data Γ g s x y) (l : Restriction)
    (w : Pf Γ (stepF g s y z) 0) : Pf Γ (stepF g s x z) (2^180+598) := by
  refine build (d:=2^180+512)
    (pad (unpack h.xy).left.pf (by decide))
    (pad (unpack w).right.left.pf (by decide))
    (pad (unpack h.xy).right.right.left.pf (by decide)) ?_
  intro m Δ σ j t r i c b
  have a : At Δ (σ g) (σ s) (σ x) (σ y) t := ⟨h.map j,i,c⟩
  have e := evalAt a.xy i c b
  have f := evalAt (stepCarry j w) i c (a.transfer l b)
  exact pad (consChain (pad e (by decide : max 0 0 + 80 ≤ 2^180+446)) f) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose
end
