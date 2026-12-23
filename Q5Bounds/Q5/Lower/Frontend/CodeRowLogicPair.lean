import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertPair
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTag

/-! # Reading pair expressions with both operand guards

A repeated inversion can descend into either operand. Preserve both
depth estimates and both number guards through the second opening.
The equality transport rules let the decoder identify every resulting
slot with the one in its parsed row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf extra pad get ap)
open SetArithmetic (rename Slots three)
open GraphKit (depth depth_rename)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (wks top prev graph operation)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open private Line.rename_comp Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E}

open private operationProof recover twice Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc.room room'
  from Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertPair

theorem openPairFull (A : Base Γ)
    (t : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b))) 0)
    (small : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (.bin .pair a b))) ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x y, Pf Δ (number x) 0 → Pf Δ (number y) 0 →
      Pf Δ (pairF x y (g z)) 0 →
      Pf Δ (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
        (graph (wks (wks ρ)) top a)) 0 →
      Pf Δ (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
        (graph (wks (wks (wks ρ))) top b)) 0 →
      depth (test s.bind.bind (Fin.cases x (Fin.cases (g z) (g ∘ f)))
        (graph (wks (wks ρ)) top a)) ≤ 2^245 →
      depth (test s.bind.bind.bind (Fin.cases y (Fin.cases x (Fin.cases (g z) (g ∘ f))))
        (graph (wks (wks (wks ρ))) top b)) ≤ 2^245 →
      Pf Δ .bot d) : Pf Γ .bot (d+2^226) := by
  rw [MatrixEval.Limited.graph] at t small
  refine pad (openBound (d:=d+2^225+240) t small le_rfl ?_) (Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc.room d)
  intro n' Δ g j x nx l q sl sq
  refine openBound (d:=d+2^225) q sq le_rfl ?_
  intro n'' Θ u k y ny r op sr _
  have i := Force.comp j k
  have eq := twice g u z x f
  have l' := Strong.carry k l
  unfold test at l'
  rw [Line.rename_comp,eq] at l'
  rw [eq] at r sr op
  have v := operationProof s (u x) y (u (g z)) ((u ∘ g) ∘ f) op
  have pair := recover (A.map i) (Values.num k nx) ny v
  let P := pairF (u x) y (u (g z))
  have j' := Force.comp i (Force.addContext Θ P)
  have nx' : Pf Θ (number (u x)) 0 := (Values.num k nx).enlarge (by decide) le_rfl
  have ny' : Pf Θ (number y) 0 := ny.enlarge (by decide) le_rfl
  have w := body (g:=u ∘ g) j' (u x) y (extra P nx') (extra P ny') (get List.mem_cons_self)
    (extra P l') (extra P r) (by simpa only [test,depth_rename] using sl) sr
  exact pad (w.inlineProof pair) (room' d)

theorem movePair {u v w : Fin n} (A : Base Γ) (p : Pf Γ (pairF x y z) 0)
    (l : Pf Γ (.eq x u) (2^225)) (r : Pf Γ (.eq y v) (2^225))
    (t : Pf Γ (.eq z w) (2^225)) : Pf Γ (pairF u v w) (2^226) := by
  have a : Order.AtRank.Agree Strong.K Γ (three x y z) (three u v w) (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) A.eq l⟩
    · exact ⟨pad r (by decide),Order.AtRank.symm (by decide) A.eq r⟩
    exact ⟨pad t (by decide),Order.AtRank.symm (by decide) A.eq t⟩
  have h := Order.AtRank.congr A.eq (pairF 0 1 2)
    (by rw [Commutative.pairDepth]; decide) _ _ a (by decide)
  rw [Line.rename_pair,Line.rename_pair,Commutative.pairDepth] at h
  exact pad (ap h p) (by decide)

theorem moveNumeral (A : Base Γ) (i : Nat) (hi : i ≤ 31)
    (p : Pf Γ (numeralF x i) (2^225)) (e : Pf Γ (.eq x y) (2^225)) :
    Pf Γ (numeralF y i) (2^226) := by
  have sm := literalSizeAll (0 : Fin 1) i
  have a : Order.AtRank.Agree Strong.K Γ (fun _ : Fin 1 => x) (fun _ => y) (2^225+5) :=
    fun _ => ⟨pad e (by decide),Order.AtRank.symm (by decide) A.eq e⟩
  have h := Order.AtRank.congr A.eq (numeralF (0 : Fin 1) i)
    (by unfold Strong.K; omega) _ _ a (by decide)
  rw [Line.rename_num,Line.rename_num] at h
  exact pad (ap h p) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
