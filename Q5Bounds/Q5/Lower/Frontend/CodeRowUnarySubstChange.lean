import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstDecode

/-! # Writing a field of the substitution table

Both the table parameter and the address may be decomposed at fresh
variables. Pair cancellation identifies every coordinate used in the
semantic field, including the arity and the substitution vector.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Source.Forcing
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf get carry extra fit room ap pad)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap Address withAddressUpTo)
open MP.Tag (mapPair cancel)
open MP.Tag.Shell (injective)
open private Line.rename_and Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {i U T D N v z x y p h r w N' v' z' x' y' : Fin n}

private def eight (U T D N v z x y : Fin n) : Fin 8 → Fin n :=
  Fin.cases U (Fin.cases T (Fin.cases D (Fin.cases N (Decoder.four v z x y))))

theorem changeField (C : MP.Context Γ U) (src : Pf Γ (field j U T D N v z x y) d)
    (en : Pf Γ (.eq N N') (2^225)) (ev : Pf Γ (.eq v v') (2^225))
    (ez : Pf Γ (.eq z z') (2^225)) (ex : Pf Γ (.eq x x') (2^225))
    (ey : Pf Γ (.eq y y') (2^225)) :
    Pf Γ (field j U T D N' v' z' x' y') (max d (2^225)+3000) := by
  have e (z : Fin n) : Pf Γ (.eq z z) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) C.env z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (eight U T D N v z x y)
      (eight U T D N' v' z' x' y') (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))))))
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨pad en (by decide),Order.AtRank.symm (by decide) C.env en⟩
    · exact ⟨pad ev (by decide),Order.AtRank.symm (by decide) C.env ev⟩
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) C.env ez⟩
    · exact ⟨pad ex (by decide),Order.AtRank.symm (by decide) C.env ex⟩
    · exact ⟨pad ey (by decide),Order.AtRank.symm (by decide) C.env ey⟩
  have sz := fieldBound j (0 : Fin 8) 1 2 3 4 5 6 7
  have l := Order.AtRank.congr C.env (field j 0 1 2 3 4 5 6 7)
    (by unfold Strong.K;omega) _ _ w (by decide)
  rw [fieldMap,fieldMap] at l
  exact pad (ap l src) (by omega)

theorem atIntro (hj : j ≤ 4)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z x y, Pf Δ (index j (g i) z x y) 0 →
      Pf Δ (field j (g U) (g T) (g D) (g N) (g v) z x y) d) :
    Pf Γ (atIndex j i U T D N v) (d+14) := by
  let P := index j i.succ.succ.succ 2 1 0
  let H := Γ.map (rename Fin.succ)
  let Θ := H.map (rename Fin.succ)
  have a : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have b : Force.extend Fin.succ H Θ := fun _ h => List.mem_map_of_mem h
  have e := Force.comp a (Force.comp b (Strong.bind Θ P))
  have u := body e 2 1 0 (get List.mem_cons_self)
  have sz := indexBound hj i U T D N v
  apply u.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [atIndex,depth] at sz
  simp only [depth,P,Function.comp_apply] at sz ⊢
  unfold Strong.K
  omega

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
end
