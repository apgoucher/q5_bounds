import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonAllocate
import Q5Bounds.Q5.Lower.Frontend.CodeTableInduction
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonSupply

/-! # Tabulating the answer of the arithmetic evaluator

A finite evaluation supplies a semantic address predicate, its length,
and one positive row. The two test derivations can read any address via
the universal equations of the table. The same equations turn the
positive semantic row into an actual divisor of this particular product.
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

namespace Root
open Row.Rejection.Trail (above)
open Row.Rejection.Probe.Logic.Special
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Values (num)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {F : HF.Formula 5} {η : Fin 4 → Fin n}

structure Result (Γ : List (HF.Formula n)) (F : HF.Formula 5) (η : Fin 4 → Fin n)
    (x w l : Fin n) : Prop where
  nl : AddSeed.Pf Γ (number l) 0
  atAnswer : ∃ z o y i h a u, AddSeed.Pf Γ (number z) 512 ∧
    AddSeed.Pf Γ (numeralF z 0) 24 ∧ AddSeed.Pf Γ (number o) 512 ∧
    AddSeed.Pf Γ (numeralF o 1) 24 ∧ AddSeed.Pf Γ (number y) 512 ∧
    AddSeed.Pf Γ (pairF w z y) 48 ∧ Alignment.Address Γ 1 i x y o h a u ∧
    AddSeed.Pf Γ (number i) 0 ∧ AddSeed.Pf Γ (.mem i l) 0 ∧
    Pf Γ (Strong.test F η i) (2^242)

def Evaluates (Γ : List (HF.Formula n)) (F : HF.Formula 5) (η : Fin 4 → Fin n)
    (X x r w l : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ L M v c, AddSeed.Pf Δ (number L) 0 → AddSeed.Pf Δ (number M) 0 →
      AddSeed.Pf Δ (number v) 0 → AddSeed.Pf Δ (number c) 0 →
      AddSeed.Pf Δ (successor v c) 0 →
      AddSeed.Pf Δ (.mem (g l) L) 0 → AddSeed.Pf Δ (.mem c L) 0 →
      AddSeed.Pf Δ (.mem M L) 0 → Pf Δ (TableInduction.rows F (g ∘ η) (g l) M v) 0 →
      Fits Δ (scan.view (cells (g X) (g x) (g r) (g w) L (g l) c M) testTerms) (2^243) ∧
      Fits Δ (scan.view (cells (g X) (g x) (g r) (g w) L (g l) c M) testFormulas) (2^243)

theorem deliverAt (A : Base Γ) (G : Ground Γ U) (reg : Registered Γ F)
    (nX : AddSeed.Pf Γ (number X) 0) (nx : AddSeed.Pf Γ (number x) 0)
    (nr : AddSeed.Pf Γ (number r) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (ans : Result Γ F η x w l) (valid : Evaluates Γ F η X x r w l)
    {Q : HF.Formula n} (sq : depth Q ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ L l c M, Answer Δ (g X) (g x) (g r) (g w) L l c M →
      Pf Δ (rename g Q) (2^244+1)) : Pf Γ Q (2^244+2^236+16) := by
  obtain ⟨z,o,y,i,h,a,u,nz,zero,no,one,ny,pr,addr,ni,lt,truth⟩ := ans.atAnswer
  let N := Q.imp .bot
  have e := Force.addContext Γ N
  have paid := reg.map e
  have fail : Pf (N::Γ) .bot (2^244+2^236) := by
    refine pad (TableInduction.withCode (q:=.bot) (d:=2^244+5302+2^234)
      (A.map e) (G.map e) paid.common paid.product paid.filter paid.size
      (AddSeed.pad (num e ans.nl) (by decide)) η (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f j M v c nm nv nc step law
    let xs := [f X,f x,f r,f l,c,M]
    have t := Force.comp e j
    have nums : ∀ x ∈ xs, AddSeed.Pf Δ (number x) 0 := by
      simp only [xs,List.forall_mem_cons]
      exact ⟨num j (num e nX),num j (num e nx),num j (num e nr),num j (num e ans.nl),nc,nm,by simp⟩
    refine above (Q:=.bot) (d:=2^244+5302) (A.map t) xs nm nums (by simp [xs])
      (of_decide_eq_true rfl) ?_
    intro m₁ Θ g k L nL bounds
    have tk := Force.comp t k
    have ni₂ := num tk ni
    refine Counter.factorAt (d:=2^244+2) (A.map tk) (AddSeed.pad (num k nm) (by decide))
      ni₂ ?_
    intro m₂ Ξ q j₂ s b D md
    have t₂ := Force.comp k j₂
    have t₃ := Force.comp j t₂
    have t₄ := Force.comp e t₃
    have A' := A.map t₄
    have sm (y : Fin m) (a : y ∈ xs) : Small Ξ (q L) (q (g y)) (2^230) := by
      have h := Small.mkFrom A'.facts (AddSeed.pad (num t₂ (nums y a)) (by decide))
        (AddSeed.pad (num j₂ nL) (by decide))
        (AddSeed.pad (DecoderArithmetic.Values.carry j₂ (bounds y a)) (by decide))
      exact ⟨pad h.num (by decide),pad h.lt (by decide)⟩
    have code := carry t₂ law
    rw [TableInduction.renameRows] at code
    have hit := carry t₄ truth
    rw [Strong.renameTest] at hit
    have il := DecoderArithmetic.Values.carry t₄ lt
    have read := TableInduction.read reg.size code md il
    have size := TableInduction.equationSize (σ:=(q ∘ g) ∘ f ∘ η) reg.size
      (q (g v)) (q (g (f i))) D
    have out := ap (read.right (Strong.fit (size.trans (by decide)))) hit
    have jL := num j₂ nL
    have cl := DecoderArithmetic.Values.carry j₂ (bounds c (by simp [xs]))
    have ll := DecoderArithmetic.Values.carry j₂ (bounds (f l) (by simp [xs]))
    have ml := DecoderArithmetic.Values.carry j₂ (bounds M (by simp [xs]))
    have sc := DecoderArithmetic.Values.succMap t₂ step
    have nm₂ := num t₂ nm
    have nv₂ := num t₂ nv
    have nc₂ := num t₂ nc
    have nl₄ := num t₄ ans.nl
    have tests := valid t₄ (q L) (q (g M)) (q (g v)) (q (g c))
      jL nm₂ nv₂ nc₂ sc ll cl ml code
    have init := DecoderArithmetic.Values.carry t₄ zero
    have endLit := DecoderArithmetic.Values.carry t₄ one
    have pair := DecoderArithmetic.Values.carry t₄ pr
    rw [Line.rename_num] at init endLit
    rw [Line.rename_pair] at pair
    have fin := body t₄ (q L) (q (g (f l))) (q (g c)) (q (g M))
      ⟨AddSeed.pad (num t₄ nw) (by decide),AddSeed.pad jL (by decide),
        AddSeed.pad nl₄ (by decide),AddSeed.pad nc₂ (by decide),
        AddSeed.pad nm₂ (by decide),sm (f x) (by simp [xs]),sm (f r) (by simp [xs]),
        sm (f X) (by simp [xs]),sm (f l) (by simp [xs]),sm c (by simp [xs]),sm M (by simp [xs]),
        cl,tests.1,tests.2,_,_,_,_,_,_,_,_,_,_,_,num t₄ nz,init,num t₄ no,endLit,num t₄ ny,
        pair,sc,addr.map t₄,md,il,pad out (by decide)⟩
    have noQ := carry t₃ (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at noQ
    rw [rename] at noQ
    exact ap noQ fin
  apply fail.impI.classical.enlarge _ (by decide)
  simp only [N,price,Strong.K,depth]
  omega

/-- A semantic proof may introduce the finite set and its length in a
later extension, including under the two root non-rejection tests. -/
def Provides (Γ : List (HF.Formula n)) (X x r w : Fin n) : Prop :=
  (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ F η l, Registered Δ F → Result Δ F η (f x) (f w) l →
      Evaluates Δ F η (f X) (f x) (f r) (f w) l →
      Pf Δ .bot (2^244+2^237)) → Pf Γ .bot (2^244+2^239)

open HistoryAgreement (background)
open Row.Rejection.Probe
open Row.MP (sat)

def Semantic (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ Prepared.slots) x z p u a ν →
    Pf Γ (number (ρ 6)) 0 → Pf Γ (number (ρ 3)) 0 →
    ∀ b, Pf Γ (number b) 0 → AddSeed.Pf Γ (numeralF z 0) 0 →
    Logic.Read Γ b b b b (shell .x) a →
    ∀ w τ, Pf Γ (.mem w (ρ 0)) 0 → Pf Γ (ordered w ν τ) 0 →
    Pf Γ (.mem τ (ρ 0)) 0 → Pf Γ (number w) 0 → Pf Γ (sat (ρ 0) (ρ 1) b τ) 0 →
    Provides Γ (ρ 6) x (ρ 3) w

theorem toTables {Ω : List (HF.Formula 1)} {G : HF.Formula 1} (run : Semantic Ω G) :
    Tables Ω G := by
  intro n Γ ρ x z p u a ν ext B nX nr b nb zero tree w τ mw stack live nw ok Q sq use
  let N := Q.imp .bot
  have j := Force.addContext Γ N
  have fail : Pf (N :: Γ) .bot (2^244+2^239) := by
    refine run (Force.comp ext j) (B.map j) (Strong.extra N nX) (Strong.extra N nr)
      b (Strong.extra N nb) (AddSeed.extra N zero) (tree.map j)
      w τ (Strong.extra N mw) (Strong.extra N stack) (Strong.extra N live)
      (Strong.extra N nw) (Strong.extra N ok) ?_
    intro m Δ f e F η l reg ans valid
    have t := Force.comp j e
    have C := B.map t
    have nX' := Row.MP.numMap t nX
    have nr' := Row.MP.numMap t nr
    have nw' := Row.MP.numMap t nw
    refine pad (deliverAt (Q:=.bot) C.book.basis C.book.ground reg
      nX'.arithmetic C.nx.arithmetic nr'.arithmetic nw'.arithmetic ans valid
      (of_decide_eq_true rfl) ?_) (by decide)
    intro k Θ g y L l c M rows
    have j' := Force.comp e y
    have neg := carry j' (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at neg
    rw [rename] at neg
    have j'' := Force.comp j j'
    have delivered := use j'' L l c M rows
    exact ap neg delivered
  apply fail.impI.classical.enlarge _ (by decide)
  simp only [N,price,Strong.K,depth]
  omega

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
