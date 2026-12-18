import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval

/-! # Witness choices and row assumptions in the schema scanner -/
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

theorem mapped {p : MatrixEval.P} (q : Fits Θ (st.view (g ∘ ρ) p) d)
    (sm : depth (st.view ρ p) ≤ 2^245) :
    Pf Θ (rename g (st.view ρ p)) d := by
  rw [Stage.view,Line.rename_comp]
  exact q (by rw [Stage.view,depth_rename] at sm ⊢;exact sm)

theorem labelAt (A : Base Γ) (hj : j ≤ 31)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ z,
      AddSeed.Pf Θ (number z) 0 → AddSeed.Pf Θ (numeralF z j) 0 →
      Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+50000) := by
  intro size
  refine pad (chooseLabel (d:=d) A hj size ?_) (by omega)
  intro o Θ g i z nz lab
  exact mapped (go i z nz lab) size

theorem successorAt (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 0)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ z,
      AddSeed.Pf Θ (number z) 0 → AddSeed.Pf Θ (successor (g x) z) 0 →
      Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+1000) := by
  intro size
  refine Trail.nextNumber A nx size ?_
  intro o Θ g i z nz step
  exact mapped (go i z nz step) size

theorem pairAt (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ z,
      AddSeed.Pf Θ (number z) 0 → AddSeed.Pf Θ (pairF (g x) (g y) z) 0 →
      Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+3400) := by
  intro size
  let P := st.view ρ goal
  let N := P.imp .bot
  let i := Force.addContext Γ N
  have no : Pf (N::Γ) .bot (d+1+3300) := by
    refine Probe.Logic.Special.Counter.join (d:=d+1) (A.map i)
      (DecoderArithmetic.Values.num i nx) (DecoderArithmetic.Values.num i ny) ?_
    intro Θ j nz pair
    let e := Force.comp i j
    have w := mapped (g:=Fin.succ) (ρ:=ρ) (go e 0 nz pair) size
    exact ap (carry j (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)) w
  apply no.impI.classical.enlarge _ (by omega)
  change depth P ≤ _ at size
  simp only [price,Strong.K,N,depth]
  omega

theorem Placed.premise (a : Placed Γ G Λ S st ρ L r R l M c v)
    (form : Bool) (cw : Input Γ st ρ α w) (ca : Input Γ st ρ β x) (cb : Input Γ st ρ γ y)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Pf Θ (row form (S 2) (S 4) (S 3) w x y) 0 → Fits Θ (st.view ρ goal) d) :
    Fits Γ (st.view ρ (.imp (MatrixEval.Table.row (if form then 1 else 0) α β γ) goal))
      (max d (2^232+25000)+6) := by
  let H := st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ)
  let D := row form (S 2) (S 4) (S 3) w x y
  change Fits Γ (H.imp (st.view ρ goal)) _
  intro size
  have hs := size
  rw [depth] at hs
  have low := a.read (form:=form) cw ca cb (by change depth H ≤ _; omega)
  have hd : depth D ≤ 203 := rowSize ..
  have act := (go (Force.addContext Γ D) (get List.mem_cons_self)).imp
    (by rw [depth];omega)
  exact (ap (extra H act) low).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K;omega)) (by omega)

theorem litTree {j d : Nat} (nx : AddSeed.Pf Γ (number x) 0)
    (lab : AddSeed.Pf Γ (numeralF x j) 0) (hj : j ≤ 31) :
    Tree Γ st.slots ρ st.reg (.lit j) x d :=
  .lit (AddSeed.pad nx (by decide)) hj (AddSeed.pad lab (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
