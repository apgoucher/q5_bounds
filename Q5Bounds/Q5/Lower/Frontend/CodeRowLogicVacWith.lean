import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacFiltered

/-! # Separating the two tests before the bounded arithmetic construction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r M H J w h v s u B : Fin n}

open DecoderArithmetic.Values (closedMap)
open MP.Witness.Reach.Pure (Mod Div)
open Logic.Finite (Stage Bit)
open Strong (room)
open GraphKit (depth_rename)
open Source.Forcing.Decoder (four four_map)
open Special.Alignment (Address member memberSize code codeSize)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {form : Bool} {q : HF.Formula n}

private theorem separate (R : HF.Formula 5) (hR : depth R ≤ 1000)
    (pay : Order.closed n (RawSeparate.sepF R) ∈ Γ)
    (l a b c x : Fin n) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ J, Pf Δ (Strong.law R (f l) J (four (f a) (f b) (f c) (f x))) 0 →
        Pf Δ (rename f q) d) :
    Pf Γ q (max d 10 + 48) := by
  let σ := four a b c x
  let P := Strong.law R l.succ 0 (Fin.succ ∘ σ)
  have i := Strong.bind Γ P
  have y := Strong.separate pay hR l σ
  have t : Pf (P :: Γ.map (rename Fin.succ))
      (Strong.law R l.succ 0 (four a.succ b.succ c.succ x.succ)) 0 := by
    unfold P σ
    rw [four_map]
    exact get List.mem_cons_self
  exact pad (y.exE (p:=P) (q:=q) (body i 0 t)
    (room ((Strong.subsetSize hR l σ).trans (by decide)))
    (by unfold price Strong.K; omega)) (by omega)

theorem withFiltered (A : Base Γ) (G : Ground Γ U)
    (pay₁ : Order.closed n (RawSeparate.sepF Finite.multipleTest) ∈ Γ)
    (pay₂ : Order.closed n (RawSeparate.sepF Finite.productTest) ∈ Γ)
    (pay₃ : Order.closed n (RawSeparate.sepF (code false)) ∈ Γ)
    (pay₄ : Order.closed n (RawSeparate.sepF acceptCode) ∈ Γ)
    (nl : AddSeed.Pf Γ (number l) 512) (T D e p c : Fin n)
    (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M v, AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
        Filtered Δ (f U) (f T) (f D) (f e) (f p) (f c) (f l) M v → Pf Δ (rename f q) d) :
    Pf Γ q (max d (2^232+2^230)+10100) := by
  refine pad (separate (d:=max (max d (2^232+2^230)+10000) 10 +48)
    (code false) ((codeSize false).trans (by decide)) pay₃ l U T D e sq ?_) (by omega)
  intro m Δ f i J first
  refine separate (d:=max d (2^232+2^230)+10000)
    acceptCode (acceptCodeSize.trans (by decide)) (closedMap i pay₄)
    J (f e) (f p) (f c) (f e) (by rw [depth_rename]; exact sq) ?_
  intro l' Θ g j H second
  have s := Force.comp i j
  refine Finite.build (d:=d) (A.map s) (G.map s) (closedMap s pay₁)
    (closedMap s pay₂) (DecoderArithmetic.Values.num s nl) H
    (by rw [depth_rename,depth_rename]; exact sq) ?_
  intro k Ξ h r M v nm nv st
  have t := carry (Force.comp j r) first
  have u := carry r second
  rw [Strong.renameLaw,four_map] at t u
  rw [Line.rename_comp,Line.rename_comp]
  exact body (Force.comp i (Force.comp j r)) M v nm nv ⟨h (g J),h H,t,u,st⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
