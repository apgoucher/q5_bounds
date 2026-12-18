import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCode

/-! # Comparing and decoding witnesses for a row index -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

variable {j j' : Nat} {h w r' h' w' z' a' b' : Fin n}

theorem Address.toRow (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (src : Pf Γ (member insert i U T D x) d) :
    Pf Γ (row insert form U T D x z a b) (d+200) := by
  have v : Pf Γ (atIndex insert form i U T D x) (d+24) := by
    have s := fit ((memberSize insert i U T D x).trans (by decide))
    cases form
    · exact src.left s
    · exact src.right s
  have sz := atIndexSize insert form i U T D x
  have u := (v.allE z).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  simp only [atIndex,depth] at sz
  have v' := (u.allE a).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename] at v'
  have e := (v'.allE b).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename,indexMap,rowMap] at e
  exact pad (ap e (q.read (by split <;> decide))) (by omega)

private theorem changePair (A : MP.Context Γ U) (eq : Pf Γ (.eq s t) (2^224+2048))
    (h : Pf Γ (pairF a b s) 24) : Pf Γ (pairF a b t) (2^224+4096) := by
  have e (z : Fin n) : Pf Γ (.eq z z) (2^224+2053) :=
    pad (Order.AtRank.refl (by decide) A.env z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (three a b s) (three a b t) (2^224+2053) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.env eq⟩
  have l := Order.AtRank.congr A.env (pairF 0 1 2) (by rw [MP.Tag.size]; decide) _ _ w (by decide)
  rw [Line.rename_pair,Line.rename_pair,MP.Tag.size] at l
  exact pad (ap l h) (by decide)

open private MP.Tag.changeOutput from Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagCases

theorem Address.equal (q : Address Γ j i z a b h r w)
    (o : Address Γ j' i z' a' b' h' r' w') (C : MP.Context Γ U) :
    Pf Γ (.eq z z') (2^225) ∧ Pf Γ (.eq a a') (2^225) ∧ Pf Γ (.eq b b') (2^225) := by
  have e := (cancel injective C q.outer o.outer).2
  have y := MP.Tag.changeOutput C e q.middle
  obtain ⟨ez,ew⟩ := cancel injective C y o.middle
  have l := changePair C (pad ew (by decide)) q.inner
  obtain ⟨ea,eb⟩ := cancel injective C l o.inner
  exact ⟨pad ez (by decide),pad ea (by decide),pad eb (by decide)⟩

private def seven (U T D x z a b : Fin n) : Fin 7 → Fin n :=
  Fin.cases U (Fin.cases T (Fin.cases D (Decoder.four x z a b)))

theorem changeRow (C : MP.Context Γ U) (p : Pf Γ (row insert form U T D x z a b) d)
    (ez : Pf Γ (.eq z z') (2^225)) (ea : Pf Γ (.eq a a') (2^225))
    (eb : Pf Γ (.eq b b') (2^225)) :
    Pf Γ (row insert form U T D x z' a' b') (max d (2^225)+3000) := by
  have e (z : Fin n) : Pf Γ (.eq z z) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) C.env z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (seven U T D x z a b) (seven U T D x z' a' b') (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))))
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) C.env ez⟩
    · exact ⟨pad ea (by decide),Order.AtRank.symm (by decide) C.env ea⟩
    · exact ⟨pad eb (by decide),Order.AtRank.symm (by decide) C.env eb⟩
  have sz := rowSize insert form (0 : Fin 7) 1 2 3 4 5 6
  have l := Order.AtRank.congr C.env (row insert form 0 1 2 3 4 5 6)
    (by unfold Strong.K;omega) _ _ w (by decide)
  rw [rowMap,rowMap] at l
  exact pad (ap l p) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
