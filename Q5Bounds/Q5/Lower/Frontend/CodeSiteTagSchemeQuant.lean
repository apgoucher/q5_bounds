import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeQuantOutput

/-! # The quantified schema scanner clause -/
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

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open Probe.Logic.Special.Counter (Known)
open DecoderArithmetic.Values (num)
open MatrixEval (op)

open MatrixEval.RejectPath.TheoryCode (allAt)
open DecoderArithmetic.Values (succMap)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {x₁ y₁ x₂ y₂ i' h' w' t' z' : Fin n}

private theorem Placed.quantPrem (run : Placed Γ G Λ S st ρ L r R l M c v)
    (paid : adjoinF ∈ Λ)
    (p : Stamp Γ k x y i h w t z)
    (next : Stamp Γ k x u i' h' w' t' z')
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (nu : AddSeed.Pf Γ (number u) 0) (step : AddSeed.Pf Γ (successor y u) 0) :
    Fits Γ (st.view ρ (quantTest (if k then 1 else 0))) (2^240) := by
  have read : Input Γ st ρ (nextKey k) t' := by
    cases pos with | reg rp _ =>
      cases dep with | reg rd _ =>
        exact next.nextInput step rp rd
  refine (run.premise (d:=2^239) (goal:=emitAll k) false read (Input.reg a₁ (by decide))
    (Input.reg b₁ (by decide)) ?_).pad (by decide)
  intro Δ e child
  let q := next.map e
  have h := fromBodyRow (k:=k) (q.bit.enlarge (by decide) le_rfl)
    (q.outer.enlarge (by decide) le_rfl) (q.inner.enlarge (by decide) le_rfl) child
  exact (run.map e).quantPieces paid (p.map e) (pos.map e) (dep.map e)
    (a₁.map e) (b₁.map e) (num e nu) (succMap e step) h

private theorem quantAt (run : Placed Γ G Λ S st ρ L r R l M c v)
    (paid : adjoinF ∈ Λ)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (ny : AddSeed.Pf Γ (number y) 0) (k : Bool) :
    Fits Γ (st.view ρ (quantTest (if k then 1 else 0))) (2^241) := by
  refine (successorAt (d:=2^240+220400) run.book.basis ny ?_).pad (by decide)
  intro o₁ Θ₁ g₁ e₁ u nu step
  refine withStamp (d:=2^240+110200) (run.book.basis.map e₁) k
    (num e₁ pos.numeric) (num e₁ dep.numeric) ?_
  intro o₂ Θ₂ g₂ e₂ i h w t z stamp
  let q := Force.comp e₁ e₂
  refine withStamp (d:=2^240) (run.book.basis.map q) k
    (num q pos.numeric) (AddSeed.pad (num e₂ nu) (by decide)) ?_
  intro o₃ Θ₃ g₃ e₃ i' h' w' t' z' next
  let s := Force.comp e₂ e₃
  let j := Force.comp e₁ s
  have n := num s nu
  have a := succMap s step
  exact (run.map j).quantPrem paid (stamp.map e₃) next (pos.map j) (dep.map j)
    (a₁.map j) (b₁.map j) n a

theorem quant (paid : adjoinF ∈ Λ) : Branch G Λ quantTest := by
  intro n Γ S L r R l M c v a ρ lim k m Δ g i x y u w z p nx ny nu nw _ _
  let b := ((a.place lim).map i).push x 15 (by decide)
  let b' := (b.push y 16 (by decide)).push u 17 (by decide)
  let j := ((b'.push w 18 (by decide)).push z 19 (by decide)).push p 20 (by decide)
  exact quantAt (x:=x) (y:=y) (x₁:=u) (y₁:=w) j paid
    (.reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ nx.num.arithmetic)
    (.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ny.num.arithmetic)
    (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nu.num.arithmetic)
    (.reg ⟨.there (.there .here),rfl,rfl⟩ nw.num.arithmetic) ny.num.arithmetic k

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
