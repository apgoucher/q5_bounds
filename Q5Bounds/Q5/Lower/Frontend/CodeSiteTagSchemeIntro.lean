import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBody
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open MP.Tag (mapPair mapLit)
open MP.Tag.Shell (injective)
open MP.Tag (cancel openCode conflict)
open private MP.Tag.changeOutput from Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagCases

variable {z' a' b' : Fin n}

private def vec6 (U T D z a b : Fin n) : Fin 6 → Fin n :=
  Fin.cases U (Fin.cases T (Fin.cases D (SetArithmetic.three z a b)))

theorem changeBody (C : MP.Context Γ U) (p : Pf Γ (body k U T D z a b) d)
    (ez : Pf Γ (.eq z z') (2^225)) (ea : Pf Γ (.eq a a') (2^225))
    (eb : Pf Γ (.eq b b') (2^225)) :
    Pf Γ (body k U T D z' a' b') (max d (2^225)+3000) := by
  have e (z : Fin n) : Pf Γ (.eq z z) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) C.env z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (vec6 U T D z a b) (vec6 U T D z' a' b') (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))))
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) C.env ez⟩
    · exact ⟨pad ea (by decide),Order.AtRank.symm (by decide) C.env ea⟩
    · exact ⟨pad eb (by decide),Order.AtRank.symm (by decide) C.env eb⟩
  have sz := bodySize k (0 : Fin 6) 1 2 3 4 5
  have l := Order.AtRank.congr C.env (body k 0 1 2 3 4 5)
    (by unfold Strong.K;omega) _ _ w (by decide)
  rw [bodyMap,bodyMap] at l
  exact pad (ap l p) (by omega)

private theorem introCase (C : MP.Context Γ U) (k' : Bool)
    (label : Pf Γ (numeralF h (if k then 1 else 0)) 24)
    (outer : Pf Γ (pairF h r z) 24) (inner : Pf Γ (pairF x y r) 24)
    (p : Pf Γ (body k U T D y a b) d) :
    Pf Γ (branch k' U T D z a b) (max d (2^225)+4010) := by
  refine branchIntro (d:=max d (2^225)+4000) ?_
  intro m Δ g i x' y' f
  refine pad (openCode (e:=max d (2^225)+3000) (by split <;> decide) f
    ((bodySize ..).trans (by decide)) ?_) (by omega)
  intro l Θ t j h' r' label' outer' inner'
  have e := Force.comp i j
  rw [bodyMap]
  have c := C.map e
  obtain ⟨l,r⟩ := cancel injective c (mapPair e outer) outer'
  by_cases eq : k = k'
  · subst k'
    have u := MP.Tag.changeOutput c r (mapPair e inner)
    have w := (cancel injective c u inner').2
    have h := carry e p
    rw [bodyMap] at h
    exact changeBody c h (pad w (by decide))
      (pad (Order.AtRank.refl (by decide) c.env _) (by decide))
      (pad (Order.AtRank.refl (by decide) c.env _) (by decide))
  · have ne : (if k then 1 else 0) ≠ (if k' then 1 else 0 : Nat) := by
      cases k <;> cases k' <;> first | exact (eq rfl).elim | decide
    have err := MP.Tag.conflict c ne (by split <;> decide) (by split <;> decide)
      l (mapLit e label) label'
    let R := body k' (t (g U)) (t (g T)) (t (g D)) (t y') (t (g a)) (t (g b))
    have sz : depth R ≤ 197 := bodySize ..
    apply (extra (R.imp .bot) err).impI.classical.enlarge _ (by omega)
    simp only [Strong.K,price,depth]
    omega

theorem bodyInto (C : MP.Context Γ U)
    (label : Pf Γ (numeralF h (if k then 1 else 0)) 24)
    (outer : Pf Γ (pairF h r z) 24) (inner : Pf Γ (pairF x y r) 24)
    (p : Pf Γ (body k U T D y a b) d) :
    Pf Γ (row false U T D z a b) (max d (2^225)+4100) := by
  have sm := fit ((rowSize false U T D z a b).trans (by decide))
  exact pad ((introCase C false label outer inner p).andI (introCase C true label outer inner p) sm)
    (by omega)

theorem fromBodyRow (label : Pf Γ (numeralF h (if k then 1 else 0)) 0)
    (outer : Pf Γ (pairF h r z) 0) (inner : Pf Γ (pairF x y r) 0)
    (p : Pf Γ (row false U T D z a b) d) :
    Pf Γ (body k U T D y a b) (d+120) := by
  let j := if k then 1 else 0
  have u : DecoderArithmetic.Build Γ (MP.Tag.binary j z x y) Strong.K 72 := by
    apply DecoderArithmetic.Build.one (d:=60) r
    rw [Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,
      Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (DecoderArithmetic.done inner).and (DecoderArithmetic.done
      (Gate.taggedAt (by unfold j;split <;> decide) label outer))
  exact pad (branchUse (k:=k) p (u (fit ((binarySize ..).trans (by decide))))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
