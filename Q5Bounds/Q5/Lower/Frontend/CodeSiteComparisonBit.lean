import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonTables
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialReader
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingGuard

/-! # Extracting actual divisibility from the root and validity tests

The proof chooses the addresses before testing the two rows. The same
arithmetic selector supplies both divisibility witnesses, even though
the queries use different expressions for their three coordinates.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Index
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.Rejection
open Row.Rejection.Probe.Logic.Special
open Row.MP.Witness.Reach.Pure (Mod Div)
open Counter (readBit Coordinate location divisor payload)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open GraphKit (depth_and)

variable {σ : Fin 6 → Fin n} {G : HF.Formula 1} {ν z p u R t Y o a' : Fin n}
   {B₀ : SortContext sig} {st : Stage B₀ m} {f : Fin m → Fin n}
   {α β γ : E}

private theorem read (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Alignment.Address Γ 1 i z x y h r w) (md : Mod Γ M i t u B)
    (rc : Flag.Register st f 3 c) (rm : Flag.Register st f 4 M)
    (pp : Trail.Prepared st) (sp : Trail.Local (MatrixEval.Table.row 1 α β γ))
    (cz : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Coordinate Δ st f α z)
    (cx : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Coordinate Δ st f β x)
    (cy : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Coordinate Δ st f γ y)
    (src : Fits Γ (st.view f (MatrixEval.Table.row 1 α β γ)) d) :
    Pf Γ (Div B v) (max d (2^232)+8) := by
  let H := st.view f (MatrixEval.Table.row 1 α β γ)
  have sm : depth H ≤ 2^245 :=
    (pp.bound f _).trans (by unfold Trail.Local at sp;omega)
  let L := st.view f (.lt (Counter.location 1 α β γ) (.var 2))
  let q := st.view f (.ex 11 (payload (divisor (Counter.location 1 α β γ))))
  have h : Pf (H :: Γ) (andF L q) 0 := get List.mem_cons_self
  have sz : depth (andF L q) ≤ 2^245 := sm
  have cost : price (andF L q) ≤ Strong.K := by unfold price Strong.K; omega
  rw [depth_and] at sz
  have e := Force.addContext Γ H
  have lit := readBit (j:=1) (st:=st) (f:=f) (A.map e)
    (AddSeed.extra H sc) (addr.map e) (by decide) (md.map e) rc rm
    (cz e) (cx e) (cy e) (h.right cost) (by change depth q ≤ 2^245;omega)
  have q₀ : Pf (H::Γ) (Div B v) (2^232) := pad lit (by decide)
  have t : price (H.imp (Div B v)) ≤ Strong.K := by
    have := Row.MP.Witness.Reach.Pure.divSizeSmall B v
    simp only [price,Strong.K,depth]
    omega
  exact pad (((src sm).cut q₀).enlarge (max_le (max_le le_rfl t) le_rfl) le_rfl) (by omega)

theorem validDiv (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Alignment.Address Γ 1 i o z x h r Y) (md : Mod Γ M i t a' B)
    (one : Pf Γ (numeralF o 1) 24) (zero : Pf Γ (numeralF z 0) 24)
    (src : Fits Γ (tested.view (index X x u w L R l c M) valid) d) :
    Pf Γ (Div B v) (max d (2^232)+8) := by
  have prep : Trail.Prepared tested :=
    ((((((Trail.Prepared.start.push 9).push 10).push 14).push 2).push 3).push 4)
  have small : Trail.Local valid := by unfold Trail.Local; decide +kernel
  refine read (st:=tested) (f:=index X x u w L R l c M)
    (α:=.lit 1) (β:=.lit 0) (γ:=.var 9) A sc addr md
    ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩ prep small ?_ ?_ ?_ src
  · intro Δ e
    exact .lit (by have h := carry e one; rw [renameId] at h; exact h) (by decide)
  · intro Δ e
    exact .lit (by have h := carry e zero; rw [renameId] at h; exact h) (by decide)
  · exact fun _ => .reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ (by decide)

theorem matchDiv (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Alignment.Address Γ 1 i z x b h r Y) (md : Mod Γ M i t a' B)
    (zero : Pf Γ (numeralF z 0) 24)
    (src : Fits Γ (matched.view (link X x b u w L R l c M) matchRow) d) :
    Pf Γ (Div B v) (max d (2^232)+8) := by
  have prep : Trail.Prepared matched :=
    (((((((Trail.Prepared.start.push 9).push 10).push 11).push 14).push 2).push 3).push 4)
  have small : Trail.Local matchRow := by unfold Trail.Local; decide +kernel
  refine read (st:=matched) (f:=link X x b u w L R l c M)
    (α:=.lit 0) (β:=.var 9) (γ:=.var 10) A sc addr md
    ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩ prep small ?_ ?_ ?_ src
  · intro Δ e
    exact .lit (by have h := carry e zero; rw [renameId] at h; exact h) (by decide)
  · exact fun _ => .reg ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩ (by decide)
  · exact fun _ => .reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ (by decide)

end Index

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
