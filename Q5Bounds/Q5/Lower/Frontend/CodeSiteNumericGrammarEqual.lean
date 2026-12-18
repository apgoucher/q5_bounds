import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericCases
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectGuards
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqualityResolved

/-! # Reading both terms of the comparison at the same displacement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open Source.Forcing.Decoder (four)
open Strong (Pf pad carry get)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index)
open SetArithmetic (rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num Line.rename_plus Line.rename_number Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Row.MP (sat)
open HistoryAgreement.Graph (Ground)
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {R : HF.Formula 5}
    {U H T D : Fin n} {ρ : Fin 4 → Fin n}

namespace Truth
variable {N w x z y A S v t i : Fin n}
attribute [local irreducible] combined Rest.rest

open MatrixEval (E succ equal ltCode exCode allCode)
open Index.Grammar (TreeRule)

open Strong (K extra)
variable {a b c : Fin n}

/-- The term row may use a different numeral witness from the formula. -/
theorem termLiteral (B : Row.MP.Witness.Reach.Base Γ) {k : Nat} (hk : k ≤ 31)
    (u : Pf Γ (numeralF w k) 0) (v : Pf Γ (numeralF z k) 0)
    (row : Pf Γ (entryF 0 S N w x) 0) : Pf Γ (entryF 0 S N z x) (2^230) := by
  have eq := Policy.sameLit B hk u v
  have refl (p : Fin n) := Order.AtRank.refl (k:=K) (by decide) B.eq p
  have a : Order.AtRank.Agree K Γ (four S N w x) (four S N z x) 70005 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨pad (refl S) (by decide),pad (refl S) (by decide)⟩
    · exact ⟨pad (refl N) (by decide),pad (refl N) (by decide)⟩
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) B.eq eq⟩
    exact ⟨pad (refl x) (by decide),pad (refl x) (by decide)⟩
  have sm := entrySize (k:=0) (by decide) (0 : Fin 4) 1 2 3
  have p := Order.AtRank.congr B.eq (entryF 0 0 1 2 3) (by unfold K;omega) _ _ a (by decide)
  rw [entryMap,entryMap] at p
  exact pad (Strong.ap p row) (by omega)

theorem GrammarSite.equalityCase (site : GrammarSite Γ G s Λ A H S) (η : Nat → Fin n) :
    (TreeRule.seen 0 (.var 15) (.lit 0) (.var 17)
      (.seen 0 (.var 15) (.lit 0) (.var 18)
        (.hit 1 (.var 15) (.lit 0) (equal (.var 17) (.var 18))))).Valid Γ S η := by
  intro N w x en ew ex hx M v y em ev ey hy P z a ep ez ea
  cases en; cases em; cases ep with | var _ nn =>
  cases ex with | var _ xn =>
  cases ey with | var _ yn =>
  have sg := combinedSize (Rest.small.trans (by decide))
  refine pad (writeFormula sg site.book.basis site.dom site.law nn ez.numeric ea.numeric ?_) (by decide)
  intro m Δ f j b σ r o live row nN nz zero na _ nr no assigned
  have q := site.map j
  have l := carry j hx
  have u := carry j hy
  rw [entryMap] at l u
  cases ew.map j with | lit _ _ e₁ =>
  cases ev.map j with | lit _ _ e₂ =>
  have px := termLiteral q.book.basis (by decide) (raise0 e₁) zero l
  have py := termLiteral q.book.basis (by decide) (raise0 e₂) zero u
  let L := entryF 0 (f S) (f (η 15)) (f z) (f (η 17))
  let R := entryF 0 (f S) (f (η 15)) (f z) (f (η 18))
  let i := Force.comp (Force.addContext Δ L) (Force.addContext _ R)
  let t := q.map i
  have nx := raise0 (DecoderArithmetic.Values.num j xn)
  have ny := raise0 (DecoderArithmetic.Values.num j yn)
  have left := childTerm sg t.book.ground t.law (extra R (extra L nN)) (extra R (extra L nz))
    (extra R (extra L nx)) (extra R (extra L nr)) (get (.tail _ List.mem_cons_self))
    (extra R (extra L live)) (extra R (extra L assigned))
  have right := childTerm sg t.book.ground t.law (extra R (extra L nN)) (extra R (extra L nz))
    (extra R (extra L ny)) (extra R (extra L nr)) (get List.mem_cons_self)
    (extra R (extra L live)) (extra R (extra L assigned))
  cases ea.map (Force.comp j i) with | pair tag links _ root =>
  cases tag with | lit _ _ three =>
  cases links with | pair lab args _ mid =>
  cases lab with | lit _ _ base =>
  cases args with | pair a₁ a₂ _ pr =>
  cases a₁; cases a₂
  have out := equality t.book t.reg t.add t.fixed (raise0 three) (raise0 base)
    (raise0 root) (raise0 mid) (raise0 pr) (extra R (extra L row)) (extra R (extra L live))
    (extra R (extra L na)) (extra R (extra L nr)) (extra R (extra L no))
    (extra R (extra L zero)) (extra R (extra L zero))
    (extra R (extra L assigned)) (extra R (extra L assigned)) left right
  exact pad ((out.inlineProof (extra L py)).inlineProof px) (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
