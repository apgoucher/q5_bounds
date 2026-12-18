import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertPair
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagStage

/-! # Reading a marked address from a bounded graph

The index has the shape J(0,J(a,J(0,0))). Open each pair in the order
of evaluation. Specialise the register at the middle pair, retaining
the three individual zero witnesses for the native address proof.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry)
open SetArithmetic (Slots)
open GraphKit (depth)
open MatrixEval (Arg E)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open Probe.Calc (test openPairShort openRegister openLiteral shiftPair)
open private Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a : Fin n} {k : Nat}

private def zeroPair : E := .bin .pair (.lit 0) (.lit 0)
private def midPair (k : Nat) : E := .bin .pair (.var k) zeroPair

private theorem parseZeroPair (A : Base Γ)
    (h : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top zeroPair)) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top zeroPair)) ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ i j, Pf Δ (numeralF i 0) 0 → Pf Δ (numeralF j 0) 0 →
        Pf Δ (pairF i j (g z)) 0 → Pf Δ .bot d) : Pf Γ .bot (d+2^226+2^226) := by
  refine pad (openPairShort (a:=.lit 0) (b:=.lit 0) (d:=d+2^226) A h small ?_) (by omega)
  intro n' Δ g e i j base l r _
  have ni := openLiteral (A.map e) 0 (by decide) l
  have nj := openLiteral (A.map e) 0 (by decide) r
  let I := numeralF i 0
  let J := numeralF j 0
  let u := Force.comp (Force.addContext Δ I) (Force.addContext (I :: Δ) J)
  have c := body (Force.comp e u) i j (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (extra J (extra I base))
  exact pad ((c.inlineProof (extra I nj)).inlineProof ni) (by omega)

private theorem parseMidPair (A : Base Γ)
    (reg : ∃ i : Variable B N, ρ k = .bvar i ∧ f (s.bound i) = a)
    (h : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (midPair k))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (midPair k))) ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ i j p, Pf Δ (numeralF i 0) 0 → Pf Δ (numeralF j 0) 0 →
        Pf Δ (pairF i j p) 0 → Pf Δ (pairF (g a) p (g z)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^226+2^226+2^226+2^226) := by
  obtain ⟨r,hr,va⟩ := reg
  refine openPairShort (a:=.var k) (b:=zeroPair) (d:=d+2^226+2^226+2^226) A h small ?_
  intro n' Δ g e u p pair left right bound
  have rr : wks ρ k = .bvar (.there r) := by rw [wks,hr]; rfl
  have slot : (Fin.cases (g z) (g ∘ f) : Fin (m+1) → Fin n') (s.bind.bound (.there r)) = g a :=
    congrArg g va
  have read := openRegister (A.map e) k (.there r) rr slot left
  have middle := shiftPair (A.map e) pair read
    (Order.AtRank.refl (k:=Strong.K) (by decide) (A.map e).eq p)
  let Q := pairF (g a) p (g z)
  let c := Force.addContext Δ Q
  have w : Pf (Q :: Δ) .bot (d+2^226+2^226) := by
    refine parseZeroPair ((A.map e).map c) (extra Q right) bound ?_
    intro n'' Θ b d' i j ni nj first
    have second := carry d' (get (p:=Q) (d:=0) List.mem_cons_self)
    rw [Line.rename_pair] at second
    exact body (Force.comp (Force.comp e c) d') i j (b p) ni nj first second
  exact pad (w.inlineProof middle) (by omega)

theorem parseIndexShort (A : Base Γ) (s : Slots B [] m) (f : Fin m → Fin n) (ρ : Nat → Arg B)
    (reg : ∃ i : Variable B N, ρ k = .bvar i ∧ f (s.bound i) = a)
    (h : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (index k))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (index k))) ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ o i j p t, Pf Δ (numeralF o 0) 0 → Pf Δ (numeralF i 0) 0 → Pf Δ (numeralF j 0) 0 →
        Pf Δ (pairF i j p) 0 → Pf Δ (pairF (g a) p t) 0 → Pf Δ (pairF o t (g z)) 0 →
        Pf Δ .bot d) : Pf Γ .bot (d+2^229) := by
  obtain ⟨r,hr,va⟩ := reg
  refine pad (openPairShort (a:=.lit 0) (b:=midPair k)
    (d:=d+2^226+2^226+2^226+2^226+2^225) A h small ?_) (by omega)
  intro n' Δ g e o t outer left right bound
  have no := openLiteral (A.map e) 0 (by decide) left
  let Q := numeralF o 0
  let c := Force.addContext Δ Q
  have rr : wks (wks ρ) k = .bvar (.there (.there r)) := by rw [wks,wks,hr]; rfl
  have slot : (Fin.cases o (Fin.cases (g z) (g ∘ f)) : Fin (m+2) → Fin n')
      (s.bind.bind.bound (.there (.there r))) = g a := congrArg g va
  have w : Pf (Q :: Δ) .bot (d+2^226+2^226+2^226+2^226) := by
    refine parseMidPair ((A.map e).map c) ⟨_,rr,slot⟩ (extra Q right) bound ?_
    intro n'' Θ b d' i j p ni nj first middle
    have zero := carry d' (get (p:=Q) (d:=0) List.mem_cons_self)
    have last := carry d' (extra Q outer)
    rw [Line.rename_num] at zero
    rw [Line.rename_pair] at last
    exact body (Force.comp (Force.comp e c) d') (b o) i j p (b t) zero ni nj first middle last
  exact pad (w.inlineProof no) (by omega)

theorem parseIndex (A : Base Γ) (s : Slots B [] m) (f : Fin m → Fin n) (ρ : Nat → Arg B)
    (reg : ∃ i : Variable B N, ρ k = .bvar i ∧ f (s.bound i) = a)
    (h : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (index k))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (index k))) ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ o i j p t, Pf Δ (numeralF o 0) 0 → Pf Δ (numeralF i 0) 0 → Pf Δ (numeralF j 0) 0 →
        Pf Δ (pairF i j p) 0 → Pf Δ (pairF (g a) p t) 0 → Pf Δ (pairF o t (g z)) 0 →
        Pf Δ .bot d) : Pf Γ .bot (d+2^232) := by
  exact pad (parseIndexShort A s f ρ reg h small body) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
