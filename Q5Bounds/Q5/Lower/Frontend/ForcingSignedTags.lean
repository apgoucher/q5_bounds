import Q5Bounds.Q5.Lower.Frontend.ForcingSignedMoves
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinHead

/-! # Pulling out one registered four-slot subtest -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open GraphKit (Clause NameTests)
open Source.Forcing.Realize (tests)
open Q5Bounds.DoughertyJech.Embeddings.Relations (resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {e x y z w x' y' z' w' H H' V : Fin n}

open Q5Bounds.Frontend.SetProof.Order (added)
open Order.Compose (Hit)
open Source.Forcing.Realize (branch operations tables op)
variable {P Q : HF.Formula 4} {f : Fin n → Fin m}

theorem belowImage (down : Pf Γ (downward e) h) (im : Pf Γ (entry e H H') h)
    (m : Pf Γ (.mem x H) h) : Pf Γ (image e x) (h+8) := by
  have g := Hit.mk down (show depth (downward e) ≤ 430 from of_decide_eq_true rfl)
  have b : Hit Γ ((entry e H H').imp
      (.all (.imp (.mem 0 H.succ) (image e.succ 0)))) (h+4) :=
    (g.atSlot H).atSlot H'
  have t : Hit Γ ((HF.Formula.mem x H).imp (image e x)) (max (h+4) h+3) :=
    (b.ap im).atSlot x
  exact Force.pad (t.ap m).pf (by omega)

structure Tags (Γ : List (HF.Formula n)) (e H : Fin n) (h : Nat) : Prop where
  graph : Registry Γ e
  box : Absolute.Box Γ H h
  paid : 568 ≤ h
  pair : Order.pairLaw n ∈ Γ
  witness : ∃ H', Pf Γ (entry e H H') h
  down : Pf Γ (downward e) h
  bits : ∀ j, ∃ i i', Pf Γ (.mem i H) h ∧ Pf Γ (entry e i i') h ∧
    Pf Γ (flag i j) h ∧ Pf Γ (flag i' j) h

theorem Tags.map (b : Tags Γ e H h) (u : Force.extend f Γ Δ) : Tags Δ (f e) (f H) h := by
  obtain ⟨w,hw⟩ := b.witness
  refine ⟨b.graph.map u,b.box.map u,b.paid,u _ b.pair,⟨f w,carry u hw⟩,carry u b.down,?_⟩
  intro j
  obtain ⟨i,i',l,r,t,s⟩ := b.bits j
  refine ⟨f i,f i',carry u l,carry u r,?_,?_⟩
  · cases j <;> exact carry u t
  · cases j <;> exact carry u s

def Sends (Γ : List (HF.Formula n)) (e H : Fin n) (P : HF.Formula 4) (h k : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {x y z w x' y' z' w' : Fin m} {d : Nat}, h ≤ d →
      Pf Δ (.mem x (f H)) d → Pf Δ (entry (f e) x x') d →
      Pf Δ (entry (f e) y y') d → Pf Δ (entry (f e) z z') d →
      Pf Δ (entry (f e) w w') d → Pf Δ (payload P x y z w) d →
      Pf Δ (payload P x' y' z' w') (d+k)

theorem Tags.sends (b : Tags Γ e H h) (u : Clause.move P ∈ tests.clauses)
    (s : depth P ≤ 470) : Sends Γ e H P h 122 := by
  intro m Δ f i x y z w x' y' z' w' d pay _ l j k a p
  exact sendFour (b.graph.map i) u s (b.paid.trans pay) l j k a p

theorem Sends.step (t : Sends Γ e H (Source.Forcing.Realize.branch P Q) h k) (b : Tags Γ e H h)
    (s : depth P ≤ 470) (r : depth Q ≤ 470) (j : Bool) :
    Sends Γ e H (if j then Q else P) h (k+2^16) := by
  intro m Δ f scope x y z w x' y' z' w' d pay mx xx yy zz ww p
  have tag := b.map scope
  have pay' := tag.paid.trans pay
  obtain ⟨i,i',mi,ii,li,li'⟩ := tag.bits j
  obtain ⟨D,im⟩ := tag.witness
  let O := ordered i.succ x.succ 0
  let Λ := O :: Δ.map (rename Fin.succ)
  have u := added O Δ
  have oo : Pf Λ O 0 := get List.mem_cons_self
  have mo : Pf Λ (.mem 0 (f H).succ) (d+33) :=
    ((tag.box.map u).grow pay).pair (x:=i.succ) (y:=x.succ)
      (Force.pad (carry u mi) pay) (carry u mx) (Force.pad oo (by decide))
  have src : Pf Λ (payload (Source.Forcing.Realize.branch P Q) 0 y.succ z.succ w.succ) (d+88) := by
    have q := carry u p
    rw [renPayload] at q
    have l : Pf Λ (flag i.succ j) h := by cases j <;> exact carry u li
    exact pack s r j (Force.pad l pay) (Force.pad oo (by omega)) q
  have a : Pf Λ (image (f e).succ 0) (d+41) :=
    belowImage (H:=(f H).succ) (H':=D.succ) (h:=d+33) (Force.pad (carry u tag.down) (by omega))
      (Force.pad (carry u im) (by omega)) mo
  let A := entry (f e).succ.succ 1 0
  let Ξ := A :: Λ.map (rename Fin.succ)
  have v := added A Λ
  have uv := Force.comp u v
  have no : Pf Ξ A 0 := get List.mem_cons_self
  have po : Pf Ξ (ordered i'.succ.succ x'.succ.succ 0) (d+98) :=
    sendThree (tag.graph.map uv) pay' (x:=i.succ.succ) (y:=x.succ.succ) (z:=1)
      (Force.pad (carry uv ii) pay) (carry uv xx) (Force.pad no (by omega)) (Force.pad (carry v oo) (by omega))
  have dst : Pf Ξ (payload (Source.Forcing.Realize.branch P Q) 0 y'.succ.succ z'.succ.succ w'.succ.succ)
      (d+88+k) := by
    have sr := carry v src
    rw [renPayload] at sr
    exact t (Force.comp scope uv) (x:=1) (y:=y.succ.succ) (z:=z.succ.succ)
      (w:=w.succ.succ) (by omega) (Force.pad (carry v mo) (by omega)) (Force.pad no (by omega))
      (Force.pad (carry uv yy) (by omega)) (Force.pad (carry uv zz) (by omega))
      (Force.pad (carry uv ww) (by omega)) sr
  have lf : Pf Ξ (flag i'.succ.succ j) h := by cases j <;> exact carry uv li'
  let S := if j then Q else P
  have sd : depth S ≤ 470 := by unfold S; split <;> assumption
  let G := payload S x' y' z' w'
  have gd : depth G ≤ 470 := (depth_rename ..).le.trans sd
  have child : Pf Ξ (rename Fin.succ (rename Fin.succ G)) (d+98+k+8288) := by
    unfold G
    rw [renPayload,renPayload]
    exact unpack s r j (tag.box.eqs.map uv) (Force.pad lf (by omega))
      (Force.pad po (by omega)) (Force.pad dst (by omega))
  have c := a.exE (q:=rename Fin.succ G) child (of_decide_eq_true rfl)
    (by simp only [price,K,depth_rename]; omega)
  exact Force.pad ((Order.makePairs tag.pair i x).exE (q:=G) c (of_decide_eq_true rfl)
    (by unfold price K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
