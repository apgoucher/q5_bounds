import Q5Bounds.Q5.Lower.Frontend.CodeRowTableIndex

/-! # A common unit for the three successor operations in a table entry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open AddSeed (Pf pad get extra)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (E P)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Alignment (Address)
open private Line.rename_num Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {C : SortContext sig} {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage C m} {f : Fin m → Fin n}
  {x y z a r i h w v M q l L c b u s B o : Fin n} {Q : HF.Formula n}
  {α β γ : E}

open Row.Rejection.Flag (unitTest outputGuard rightGuard addAtOne)
open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem atZero (A : Base Γ) (size : depth Q ≤ 2^245)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ (empty 0) 0 →
      Strong.Pf Δ (rename Fin.succ Q) d) :
    Strong.Pf Γ Q (d+1000) := by
  let N := number (0 : Fin (n+1))
  let S := empty (0 : Fin (n+1))
  let R := andF N S
  let Θ := R :: Γ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ R) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N :: Θ) S))
  have h : Strong.Pf Θ R 0 := Strong.get List.mem_cons_self
  have u := go j (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have c : price R ≤ Strong.K := of_decide_eq_true rfl
  have z := (u.inlineProof (Strong.extra N (h.right c))).inlineProof (h.left c)
  have t : Strong.Pf Γ (ex R) 376 := (Values.zero A.facts.data).enlarge (by decide) le_rfl
  have k : price Q + 64 ≤ Strong.K := by unfold price Strong.K; omega
  exact Strong.pad (t.exE (q:=Q) (p:=R) z (of_decide_eq_true rfl) k) (by omega)

structure Steps (Γ : List (HF.Formula n)) (o i s u B v c : Fin n) : Prop where
  one : Pf Γ (numeralF o 1) 24
  num : Pf Γ (number o) 512
  first : Pf Γ (plus i o s) 48
  next : Pf Γ (plus u o B) 48
  last : Pf Γ (plus v o c) 48

private theorem install (A : Base Γ) (m : Mod Γ M i s u B) (sc : Pf Γ (successor v c) 0)
    (nv : Strong.Pf Γ (number v) 512) (zero : Pf Γ (empty x) 0)
    (unit : Pf Γ (successor x o) 0) (no : Pf Γ (number o) 0)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Steps Δ o i s u B v c → Strong.Pf Δ Q d) : Strong.Pf Γ Q (d+8000) := by
  let X := [numeralF o 1,plus i o s,plus u o B,plus v o c]
  have e : Force.extend id Γ (X++Γ) :=
    fun p h => List.mem_append_right _ (Force.sameContext Γ p h)
  have row (k : Fin 4) {j : Nat} : Pf (X++Γ) (X.get k) j :=
    get (List.mem_append_left _ (List.get_mem X k))
  have out := go e ⟨row 0,pad (Values.num e no) (by decide),row 1,row 2,row 3⟩
  have z : Strong.Pf Γ (numeralF x 0) 0 := by rw [numeralF]; exact zero.enlarge (by decide) le_rfl
  have h : Strong.Pf Γ (successor x o) 24 := unit.enlarge (by decide) (by decide)
  have nu := outputGuard (m.product.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  refine Strong.pad (out.supplyAll (e:=8000) le_rfl ?_) (by omega)
  simp only [X,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨Strong.pad (unitTest z h) (by decide),
    addAtOne A z h (m.ni.enlarge (by decide) le_rfl) (m.first.enlarge (by decide) le_rfl),
    addAtOne A z h nu (m.last.enlarge (by decide) le_rfl),
    addAtOne A z h nv (sc.enlarge (by decide) le_rfl),fun _ hx => Strong.get hx⟩

theorem withSteps (A : Base Γ) (m : Mod Γ M i s u B)
    (sc : Pf Γ (successor v c) 0) (prod : Pf Γ (prodF q B v) 0)
    (sq : depth Q ≤ 2^245)
    (body : ∀ {m' : Nat} {Δ : List (HF.Formula m')} {g : Fin n → Fin m'},
      Force.extend g Γ Δ → ∀ o, Steps Δ o (g i) (g s) (g u) (g B) (g v) (g c) →
      Strong.Pf Δ (rename g Q) d) : Strong.Pf Γ Q (d+10000) := by
  refine Strong.pad (atZero (d:=d+9000) A sq ?_) (by omega)
  intro Θ e nz zero
  refine Strong.pad (Trail.nextNumber (d:=d+8000) (A.map e) nz
    (by rw [depth_rename]; exact sq) ?_) (by omega)
  intro r Δ g w o no unit
  have ext := Force.comp e w
  have nv := outputGuard (prod.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  rw [Line.rename_comp]
  refine install (d:=d) (A.map ext) (m.map ext) (Values.succMap ext sc)
    (MP.numMap ext nv) (Values.carry w zero) unit no ?_
  intro Ω j steps
  have final := Force.comp ext j
  exact body final o steps

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
