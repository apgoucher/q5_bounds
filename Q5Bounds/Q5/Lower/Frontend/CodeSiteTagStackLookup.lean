import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagStack
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBound
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTop
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTag
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUse

/-! # Bound variables read from a concrete stack

Drop one stack head for each successor in the literal index. The code
of the preceding variable is constructed in the enlarged context, so
the same induction applies even if that code is absent from the source.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open CodeInduction Row.Rejection
open Strong (Pf pad carry get extra)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {s : Fin 6 → Fin n} {g : Fin n → Fin m} {ρ : Fin k → Fin n} {G : HF.Formula 1}
  {U σ a z X Y Z W : Fin n} {Λ : List (HF.Formula 0)}

open GuardRewrite.Lookup (tripleDepth)
open Row.Unary.Alignment (withTagZero equalUse takeBoth)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem predIndex {i : Nat} (A : Row.MP.Witness.Reach.Base Γ)
    (hi : i+1 ≤ 31) (index : Pf Γ (numeralF z (i+1)) 0)
    {Q : HF.Formula n} (small : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, Pf Δ (number x) 0 → Pf Δ (numeralF x i) 0 → Pf Δ (successor x (f z)) 0 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (d+24000) := by
  have sz := Probe.literalSizeAll z (i+1)
  rw [numeralF] at index sz
  refine pad (takeBoth (Q:=Q) (d:=d+23000) index (by omega) small ?_) (by omega)
  intro Δ j t p
  let P := number (0 : Fin (n+1))
  let R := numeralF (0 : Fin (n+1)) i
  have h : Pf Δ P (700*i+200) := by
    have u := Probe.literalNumber (x:=0)
      (A.map (Force.comp j (Force.addContext Δ R))).facts (show i ≤ 31 by omega)
      (AddSeed.get List.mem_cons_self)
    exact pad ((u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof t) (by omega)
  have r := go (Force.comp j (Force.addContext Δ P)) 0 (get List.mem_cons_self)
    (extra P t) (extra P p)
  exact pad (r.inlineProof h) (by omega)

private theorem lookupAt (B : Supplied Γ G s Λ) (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ) (i : Fin k)
    (bound : i.val ≤ 31) (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a z) 0)
    (index : Pf Γ (numeralF z i.val) 0) :
    Pf Γ (tripleF (s 4) a σ (ρ i)) (2^232 + 40000*i.val) := by
  induction k generalizing n with
  | zero => exact i.elim0
  | succ k ih =>
    rw [Stack] at w
    obtain ⟨τ,l,h,o,v⟩ := w
    cases i using Fin.cases with
    | zero =>
      change Pf Γ (numeralF z 0) 0 at index
      rw [numeralF] at index
      exact pad (Row.Unary.Lookup.top B.basis B.ground (B.laws _ p) (pad B.terms (by decide))
        (pad live (by decide)) h o (pad na (by decide)) tag index) (by rw [Fin.val_zero];decide)
    | succ i =>
      rw [Fin.val_succ] at bound index ⊢
      refine pad (predIndex (d:=2^232+40000*i.val+10008) B.basis bound index
        (by rw [tripleDepth];decide) ?_) (by omega)
      intro m Δ f e x nx ix step
      rw [Term.tripleMap]
      refine withTagZero (d:=2^232+40000*i.val+8) (B.basis.map e) (pad nx (by decide))
        (by rw [tripleDepth];decide) ?_
      intro t Θ r j b nb prev
      rw [Term.tripleMap]
      have g := Force.comp e j
      have C := B.map g
      have ord := carry g o
      rw [Order.renameOrdered] at ord
      have z' : Pf Θ (successor (r x) (r (f z))) 0 := carry j step
      have cur := Row.MP.Tag.mapTag g tag
      have paths : Term.SameLookup Θ (r (f σ)) (r (f τ)) (r (f a)) b := Row.Unary.Lookup.boundTail C.basis C.ground (pad ord (by decide))
        (C.laws _ p) (Row.MP.numMap j nx) z' cur prev
      have e' := Term.transferRaw C.basis C.ground (pad C.terms (by decide))
        (pad (carry g l) (by decide)) (pad (carry g live) (by decide)) (pad nb (by decide))
        (pad (Row.MP.numMap g na) (by decide)) prev cur (by decide) (by decide)
        (fun a t => (paths a t).symm)
      have ix' := carry j ix
      rw [Line.rename_num] at ix'
      have old := ih C (carry g l) (v.map g) i (by omega) nb prev ix'
      exact pad (equalUse e' old) (by omega)

theorem lookup (B : Supplied Γ G s Λ) (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ) (i : Fin k)
    (bound : i.val ≤ 31) (na : Pf Γ (number a) 0)
    (read : Probe.Logic.Read Γ X Y Z W (.node (.lit 0) (.lit i.val)) a) :
    Pf Γ (tripleF (s 4) a σ (ρ i)) (2^234) := by
  cases read with
  | @pair t v _ _ _ _ _ outer l r =>
    cases l with
    | lit tag =>
      cases r with
      | lit index =>
        let P := tagged 0 a v
        let e := Force.addContext Γ P
        have y := lookupAt (B.map e) p (extra P live) (w.map e) i bound
          (extra P na) (z:=v) (get List.mem_cons_self) (extra P index)
        exact pad (y.inlineProof (Gate.taggedAt (by decide) tag outer)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
