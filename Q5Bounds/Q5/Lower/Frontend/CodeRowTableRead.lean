import Q5Bounds.Q5.Lower.Frontend.CodeRowTableLive

/-! # Decoding an actual premise at its computed address -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

open DecoderArithmetic.Values (num)
variable {μ : Mode n}

structure Input (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (a : E) (x : Fin n) : Prop where
  nat : AddSeed.Pf Γ (number x) 512
  point : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
    Force.extend g Γ Δ → Coordinate Δ t (g ∘ f) a (g x)

theorem Input.reg (r : Tree Γ t.slots f t.reg (.var j) x 3) (safe : j ≠ 11) :
    Input Γ t f (.var j) x := by
  refine ⟨r.numeric,?_⟩
  intro u Δ g e
  cases r.map e with
  | reg h _ => exact Coordinate.reg h safe

theorem Input.next (r : Tree Γ t.slots f t.reg (.var 15) z 3)
    (nw : AddSeed.Pf Γ (number w) 512) (step : Pf Γ (successor z w) 0) :
    Input Γ t f (plus (.var 15) (.lit 1)) w := by
  refine ⟨nw,?_⟩
  intro u Δ g e
  cases r.map e with
  | reg h _ =>
    have tr : Pf Δ (successor (g z) (g w)) 0 := carry e step
    exact Coordinate.next h (by decide) (pad tr (by decide))

theorem Mode.Holds.readAt (data : μ.Holds Γ ρ l M v)
    (out : Output Γ t f L R l M c v)
    (addr : Alignment.Address Γ (if form then 1 else 0) i z a b h r w)
    {s X Y : Fin n} (md : MP.Witness.Reach.Pure.Mod Γ M i s X Y)
    (cz : Coordinate Γ t f α z) (ca : Coordinate Γ t f β a) (cb : Coordinate Γ t f γ b)
    (src : Pf Γ (t.view f (row (if form then 1 else 0) α β γ)) 0)
    (sm : depth (t.view f (row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf Γ (μ.cell ρ form z a b) (2^232) := by
  cases μ with
  | subst =>
    cases form <;>
      exact One.Counter.Sub.readEntry out.A data out.succ (by decide) addr md
        out.len out.val out.factor cz ca cb src sm
  | one =>
    exact One.Counter.readEntry (form:=form) out.A data out.succ addr md
      out.len out.val out.factor cz ca cb src sm
  | inst =>
    exact readEntry (form:=form) out.A data out.succ addr md
      out.len out.val out.factor cz ca cb src sm

theorem Live.fromRow (run : Live Γ t f ρ μ z) (flag : Bool)
    (cw : Input Γ t f α w) (ca : Input Γ t f β a) (cb : Input Γ t f γ b)
    (sm : depth (t.view f (row (if flag then 1 else 0) α β γ)) ≤ 2^245) :
    Pf (t.view f (row (if flag then 1 else 0) α β γ) :: Γ) (μ.cell ρ flag w a b)
      (2^232+25000) := by
  obtain ⟨L,R,l,M,c,v,out,rad,data⟩ := run.table
  let H := t.view f (row (if flag then 1 else 0) α β γ)
  let D := μ.cell ρ flag w a b
  let N := D.imp .bot
  let i := Force.comp (Force.addContext Γ H) (Force.addContext (H::Γ) N)
  have bad : Pf (N::H::Γ) .bot (2^232+24000) := by
    refine pad (chooseLabel (Q:=.bot) (j:=if flag then 1 else 0)
      (d:=2^232+15500) (out.A.map i) (by split <;> decide) (of_decide_eq_true rfl) ?_)
      (by split <;> decide)
    intro u Δ g e label nl tag
    let j := Force.comp i e
    change Pf Δ .bot _
    refine pad (locate (k:=if flag then 1 else 0) (d:=2^232+2) (out.A.map j)
      (num j out.nfactor) (AddSeed.pad nl (by decide)) (AddSeed.pad tag (by decide))
      (num j cw.nat) (num j ca.nat) (num j cb.nat) ?_) (by decide)
    intro m Θ h k idx r w₀ s X Y addr md
    let tr := Force.comp e k
    let ex := Force.comp i tr
    have has := carry tr (get (Γ:=N::H::Γ) (p:=H) (d:=0) (.tail _ List.mem_cons_self))
    have no := carry tr (get (Γ:=N::H::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold H Stage.view at has
    rw [Line.rename_comp] at has
    unfold N D at no
    rw [rename,rename,Mode.cellMap] at no
    have ht := (data.map ex).readAt (form:=flag) (out.map ex) addr md
      (cw.point ex) (ca.point ex) (cb.point ex) has
      (by rw [Stage.view,depth_rename] at sm ⊢; exact sm)
    exact pad (ap no ht) (by decide)
  have s : depth D ≤ 201 := Mode.cellBound ..
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,Strong.K,N,depth]
  omega

theorem Live.premise (run : Live Γ t f ρ μ z) (flag : Bool)
    (cw : Input Γ t f α w) (ca : Input Γ t f β a) (cb : Input Γ t f γ b)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (μ.cell ρ flag w a b) 0 → Fits Δ (t.view f p) d) :
    Fits Γ (t.view f (.imp (row (if flag then 1 else 0) α β γ) p))
      (max d (2^232+25000)+6) := by
  let H := t.view f (row (if flag then 1 else 0) α β γ)
  let D := μ.cell ρ flag w a b
  change Fits Γ (H.imp (t.view f p)) _
  intro size
  have hs := size
  rw [depth] at hs
  have low := run.fromRow flag cw ca cb (by change depth H ≤ _; omega)
  have hd : depth D ≤ 201 := Mode.cellBound ..
  have act := (body (Force.addContext Γ D) (get List.mem_cons_self)).imp
    (by rw [depth];omega)
  exact (ap (extra H act) low).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
