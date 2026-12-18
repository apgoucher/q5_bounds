import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeStamp
/-! # The paired key used for transfer rows -/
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

open DecoderArithmetic.Values (num)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem Stamp.bounds (p : Stamp Γ k x y i h w t z) (A : Base Γ)
    (nr : AddSeed.Pf Γ (number r) 0) (lt : Pf Γ (.mem z r) (2^234)) :
    Pf Γ (.mem x r) (2^235) ∧ Pf Γ (.mem y r) (2^235) := by
  let Q := HF.Formula.mem z r
  let F := (A.map (Force.addContext Γ Q)).facts
  have nr := AddSeed.pad (AddSeed.extra Q nr) (by decide : 0 ≤ 512)
  have nv := AddSeed.pad (AddSeed.extra Q p.nz) (by decide : 0 ≤ 512)
  have s := AddSeed.pad (AddSeed.extra Q p.sum) (by decide : 0 ≤ 48)
  have l := MP.Strict.weakStrict F nv nr
    (DecoderArithmetic.Commutative.firstSum F.data F.compare F.difference s)
    (AddSeed.get (d:=0) List.mem_cons_self)
  have v := MP.Strict.weakStrict F nv nr
    (DecoderArithmetic.Commutative.secondSum F.data F.compare F.left F.addInd F.ind F.difference s)
    (AddSeed.get (d:=0) List.mem_cons_self)
  exact ⟨pad ((l.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof lt) (by decide),
    pad ((v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof lt) (by decide)⟩

theorem Placed.transfer (a : Placed Γ G Λ S st ρ L r R l M c v)
    (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (l₁ : Tree Γ st.slots ρ st.reg α u 16)
    (l₂ : Tree Γ st.slots ρ st.reg β b 16)
    (fl : avoids 11 α) (fr : avoids 11 β)
    (src : Pf Γ (body k (S 2) (S 4) (S 3) y u b) d) :
    Fits Γ (st.view ρ (writeBody (if k then 1 else 0) α β)) (max d (2^236)+2^230) := by
  let P := st.view ρ (guardBody α)
  let Q := st.view ρ (guardBody β)
  let T := st.view ρ (testBody (if k then 1 else 0) (.var 16) α β)
  change Fits Γ (P.imp (Q.imp T)) _
  intro size
  have hs := size
  simp only [depth] at hs
  let e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  let a' := a.map e
  let q := p.map e
  let A := a'.book.basis
  have n := AddSeed.pad q.nz (by decide : 0 ≤ 512)
  have plus := Tree.add n (AddSeed.pad q.sum (by decide)) (pos.map e) (dep.map e)
  have lo := a'.sum (plus.raise (by decide)) (l₁.map e)
    (get (.tail _ List.mem_cons_self)) (by change depth P ≤ _;omega)
  have hi := a'.sum (plus.raise (by decide)) (l₂.map e)
    (get List.mem_cons_self) (by change depth Q ≤ _;omega)
  obtain ⟨lx,ly⟩ := q.bounds A a'.box.nr lo.1
  have key := a'.box.key A (j:=if k then 1 else 0) (by split <;> decide)
    (q.bit.enlarge (by decide) (by decide)) (q.outer.enlarge (by decide) (by decide))
    (q.inner.enlarge (by decide) (by decide)) lx ly
  have proof := bodyInto (k:=k) (Gate.baseContext A a'.book.ground)
    (q.bit.enlarge (by decide) (by decide)) (q.outer.enlarge (by decide) (by decide))
    (q.inner.enlarge (by decide) (by decide)) (extra Q (extra P src))
  have idx : Tree Γ st.slots ρ st.reg
      (pair (.lit (if k then 1 else 0)) (pair (.var 15) (.var 16))) t 16 :=
    .node (AddSeed.pad p.nt (by decide)) (AddSeed.pad p.outer (by decide))
      (litTree p.nh p.bit (by split <;> decide))
      (.node (AddSeed.pad p.nw (by decide)) (AddSeed.pad p.inner (by decide))
        (pos.raise (by decide)) (dep.raise (by decide)))
  have hit := a'.write (form:=false) (h:=i)
    (AddSeed.pad q.ni (by decide)) (AddSeed.pad q.empty (by decide))
    (idx.map e) (l₁.map e) (l₂.map e)
    ⟨trivial,show (15:Nat) ≠ 11 by decide,show (16:Nat) ≠ 11 by decide⟩ fl fr key
    (pad lo.2 (by decide)) (pad hi.2 (by decide)) proof
  have o : Pf (Q::P::Γ) T (max d (2^236)+2^229) :=
    pad (hit (by change depth T ≤ _;omega)) (by omega)
  apply o.impI.impI.enlarge _ (by omega)
  simp only [price,Strong.K,depth]
  omega

private theorem baseAt (a : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3) (k : Bool) :
    Fits Γ (st.view ρ (baseTest (if k then 1 else 0))) (2^241) := by
  refine (withStamp (d:=2^238) a.book.basis k pos.numeric dep.numeric ?_).pad (by decide)
  intro o Θ g e i h w t z stamp
  let b := a.map e
  have q := bottom (k:=k) (z:=g y) (D:=g (S 3)) (T:=g (S 4)) b.book.basis b.book.ground
    stamp.ni stamp.empty
  exact (b.transfer stamp (pos.map e) (dep.map e)
    (litTree stamp.ni stamp.empty (by decide)) (litTree stamp.ni stamp.empty (by decide))
    trivial trivial q).pad (by decide)

theorem base : Branch G Λ baseTest := by
  intro n Γ S L r R l M c v a ρ lim k m Δ g i x y u w z p nx ny _ _ _ _
  let b := ((a.place lim).map i).push x 15 (by decide)
  let b' := (b.push y 16 (by decide)).push u 17 (by decide)
  let j := ((b'.push w 18 (by decide)).push z 19 (by decide)).push p 20 (by decide)
  exact baseAt (x:=x) (y:=y) j
    (.reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ nx.num.arithmetic)
    (.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ny.num.arithmetic) k

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
