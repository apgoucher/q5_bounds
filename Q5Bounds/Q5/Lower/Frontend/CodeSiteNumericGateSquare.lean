import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastScan
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateSuccessor

/-! # A live carrier for every numerical iteration graph

All ordered pairs of numbers lie in the second power set of the
domain of numbers. The carrier is chosen independently of the
operation and its parameter. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.Propositional (law)
open GuardRewrite (Bi)
open Source.Forcing.Decoder (four four_map)
variable {c W S A T : Fin n} {R : HF.Formula 5} {e : Nat}

namespace Arithmetic
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Row.Unary.Lookup (withPower lower powerLaw contains subsetLive)
open private Construct.Bounds.subsetOf from Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildPair
open HistoryAgreement.Graph (within select result)
variable {L B R : Fin n} {Q : HF.Formula n} {P : HF.Formula 6} {ρ : Fin 4 → Fin n}

private theorem twoPoints (E : Order.EqEnv Γ)
    (a : Pf Γ (powerLaw N L) 24)
    (p : Pf Γ (doubleton x y w) 48)
    (mx : Pf Γ (.mem x N) d) (my : Pf Γ (.mem y N) d) :
    Pf Γ (.mem w L) (d+d+170) := by
  let D := doubleton x y w
  let X := HF.Formula.mem x N
  let Y := HF.Formula.mem y N
  have b := Construct.Bounds.subsetOf (x:=x) (y:=y) (z:=w) (a:=N)
    (((E.push D).push X).push Y) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have v := ((b.inlineProof (extra X (extra D my))).inlineProof (extra D mx)).inlineProof p
  exact pad (ap ((Row.Unary.Lookup.contains a w).right (of_decide_eq_true rfl)) v) (by omega)

structure Square (Γ : List (HF.Formula n)) (U N L B : Fin n) : Prop where
  region : Ground Γ U
  domain : Least.Domain Γ U N
  single : Pf Γ (powerLaw N L) 24
  double : Pf Γ (powerLaw L B) 24
  live : Pf Γ (.mem B U) 24

theorem Square.map (v : Square Γ U N L B) (e : Force.extend g Γ Δ) :
    Square Δ (g U) (g N) (g L) (g B) :=
  ⟨v.region.map e,v.domain.map e,carry e v.single,carry e v.double,carry e v.live⟩

private theorem Square.bounds (t : Square Γ U N L B)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (p : Pf Γ (ordered x y w) 0) : Pf Γ (.mem w B) 750 := by
  let a := x.succ.succ
  let b := y.succ.succ
  let R := andF (doubleton a a 1)
    (andF (doubleton a b 0) (doubleton 1 0 w.succ.succ))
  let j := Strong.bind Γ (ex R)
  let i := Strong.bind (ex R :: Γ.map (rename Fin.succ)) R
  let e := Force.comp j i
  have C := t.map e
  have E := C.region.site.eq
  have r : Pf (R::(ex R::Γ.map (rename Fin.succ)).map (rename Fin.succ)) R 0 :=
    get List.mem_cons_self
  have u := r.left (of_decide_eq_true rfl)
  have v := r.right (of_decide_eq_true rfl)
  have l := v.left (of_decide_eq_true rfl)
  have h := v.right (of_decide_eq_true rfl)
  have mx := C.domain.mem (Row.MP.numMap e nx)
  have my := C.domain.mem (Row.MP.numMap e ny)
  have m₁ := twoPoints E C.single (pad u (by decide)) mx mx
  have m₂ := twoPoints E C.single l mx my
  have w' := twoPoints E C.double h m₁ m₂
  have z : Pf (ex R::Γ.map (rename Fin.succ)) (ex R) 0 := get List.mem_cons_self
  have v := z.exE (q:=.mem w.succ B.succ) w' (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (p.exE (p:=ex R) (q:=.mem w B) v
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem Square.within (t : Square Γ U N L B)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) :
    Pf Γ (HistoryAgreement.Graph.within B x y) 900 := by
  let Y := ordered x.succ y.succ 0
  have k := Strong.bind Γ Y
  have a : Pf (Y :: Γ.map (rename Fin.succ)) Y 0 := get List.mem_cons_self
  have h := (t.map k).bounds (Row.MP.numMap k nx) (Row.MP.numMap k ny) a
  let body := andF (.mem 0 B.succ) Y
  have p : Pf Γ (ex Y) 228 := (AddSeed.makePairs t.region.env.pair x y).enlarge
    (by decide) le_rfl
  exact pad (p.exE (q:=ex body) (Deriv.exFresh (p:=body)
    (h.andI a (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem withSquare (B₀ : Tag.Supplied Γ G s Λ) (sq : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ N L B, Square Δ (g (s 2)) N L B → Pf Δ (rename g Q) d) :
    Pf Γ Q (max d 8193+600) := by
  refine pad (Least.withDomain (d:=max d 8193+96) B₀ (sq.trans (by decide)) ?_) (by omega)
  intro m Δ f e N dom
  have G := B₀.ground.map e
  refine pad (withPower (d:=max d 8193+48) G (pad dom.live (by decide))
    (by rw [depth_rename];exact sq) ?_) (by omega)
  intro k Θ g j L l p
  refine pad (withPower (d:=d) (G.map j) (pad l (by decide))
    (by rw [depth_rename,depth_rename];exact sq) ?_) (by omega)
  intro h Ω u i B b q
  rw [Line.rename_comp,Line.rename_comp]
  exact body (Force.comp e (Force.comp j i)) (u (g N)) (u L) B
    ⟨G.map (Force.comp j i),dom.map (Force.comp j i),carry i p,q,b⟩

theorem selectorSmall (sp : depth P ≤ 180) : depth (select P) ≤ 210 := by
  have h := congrArg depth (HistoryAgreement.Graph.shape P (n:=5) Fin.succ 0)
  simp only [Strong.test,depth_rename,HistoryAgreement.Graph.hits,depth_ex,
    HistoryAgreement.Graph.point,depth_and,DecoderLookup.orderedDepth,DecoderLookup.numberDepth,
    result] at h
  omega

def Graph (Γ : List (HF.Formula n)) (P : HF.Formula 6) (ρ : Fin 4 → Fin n)
    (U R : Fin n) : Prop :=
  depth P ≤ 180 ∧ ∃ N L B, Square Γ U N L B ∧ Pf Γ (Strong.law (select P) B R ρ) 0

theorem Graph.map (h : Graph Γ P ρ U R) (i : Force.extend g Γ Δ) :
    Graph Δ P (g ∘ ρ) (g U) (g R) := by
  obtain ⟨sp,N,L,B,s,t⟩ := h
  have t' := carry i t
  rw [Strong.renameLaw] at t'
  exact ⟨sp,g N,g L,g B,s.map i,t'⟩

theorem Graph.read (h : Graph Γ P ρ U R) (v : Pf Γ (entry R x y) 0) :
    Pf Γ (result P ρ x y) 8336 := by
  obtain ⟨sp,_,_,_,s,t⟩ := h
  exact HistoryAgreement.Graph.read s.region.env (sp.trans (by decide)) t v

theorem Graph.write (h : Graph Γ P ρ U R) (nx : Pf Γ (number x) 0)
    (ny : Pf Γ (number y) 0) (v : Pf Γ (result P ρ x y) 0) :
    Pf Γ (entry R x y) 948 := by
  obtain ⟨sp,_,_,_,s,t⟩ := h
  exact HistoryAgreement.Graph.write (sp.trans (by decide)) t v
    (pad nx (by decide)) (s.within nx ny)

theorem Graph.live (h : Graph Γ P ρ U R) : Pf Γ (.mem R U) 9000 := by
  obtain ⟨sp,_,_,B,s,t⟩ := h
  let a := HF.Formula.mem 0 R.succ
  have j := Strong.bind Γ a
  have t' := carry j t
  rw [Strong.renameLaw] at t'
  have sm := sp.trans (show 180 ≤ 500 by decide)
  have r := ap (HistoryAgreement.Graph.split sm t' 0).1 (get (d:=0) List.mem_cons_self)
  have p := r.left (fit ((Strong.partSize (HistoryAgreement.Graph.selectSize sm) ..).trans (by decide)))
  exact subsetLive s.region s.live (p.impI.allI.enlarge (of_decide_eq_true rfl) (by decide))

theorem withGraph (B₀ : Tag.Supplied Γ G s Λ) (sp : depth P ≤ 180)
    (fee : RawSeparate.sepF (select P) ∈ Λ) (ρ : Fin 4 → Fin n) (sq : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ R, Graph Δ P (g ∘ ρ) (g (s 2)) R → Pf Δ (rename g Q) d) :
    Pf Γ Q (max d 8193+700) := by
  refine pad (withSquare (d:=d+100) B₀ sq ?_) (by omega)
  intro m Δ f i N L B t
  let F := Strong.law (select P) B.succ 0 (Fin.succ ∘ f ∘ ρ)
  have v := body (Force.comp i (Strong.bind Δ F)) 0
    ⟨sp,N.succ,L.succ,B.succ,t.map (Strong.bind Δ F),get List.mem_cons_self⟩
  have small := (selectorSmall sp).trans (show 210 ≤ 1000 by decide)
  refine pad ((Strong.separate ((B₀.map i).laws _ fee) small B (f ∘ ρ)).exE
    (p:=F) (e:=d) (q:=rename f Q) ?_ (room ((Strong.subsetSize small ..).trans (by decide)))
    (room (by rw [depth_rename];omega))) (by omega)
  rw [Line.rename_comp]
  exact v

open private Line.rename_prod Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Source.Forcing.Arithmetic (prodF)

def op (mul : Bool) (x y z : Fin n) := if mul then prodF x y z else plus x y z
def graphTest (mul : Bool) : HF.Formula 6 := op mul 2 1 0
def clause (mul : Bool) : HF.Formula 5 := select (graphTest mul)

theorem opSmall (mul : Bool) (x y z : Fin n) : depth (op mul x y z) ≤ 180 := by
  cases mul with
  | false => exact (AddAdvance.graphDepth x y z).le.trans (by decide)
  | true => exact (MulAdvance.productDepth x y z).le.trans (by decide)

theorem clauseSmall (mul : Bool) : depth (clause mul) ≤ 210 :=
  selectorSmall (P:=graphTest mul) (opSmall ..)

theorem opMap (mul : Bool) (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (op mul x y z) = op mul (f x) (f y) (f z) := by
  cases mul
  · exact Line.rename_plus ..
  · exact Line.rename_prod ..

theorem resultEq (mul : Bool) (x y z : Fin n) :
    result (graphTest mul) (fun _ => x) y z = op mul x y z := by
  rw [result,graphTest,opMap]
  rfl

private theorem guards {F : HF.Formula n} (sm : depth F ≤ 150)
    (a : Pf Γ (andF (number x) (andF (number y) (andF (number z) F))) 0) :
    Pf Γ (number y) 48 ∧ Pf Γ (number z) 72 := by
  have h := a.right (fit (by simp only [depth_and,AddAdvance.numDepth];omega))
  have s := fit (p:=andF (number y) (andF (number z) F)) (by
    simp only [depth_and,AddAdvance.numDepth];omega)
  exact ⟨h.left s,(h.right s).left (fit (by simp only [depth_and,AddAdvance.numDepth];omega))⟩

theorem opGuards {mul : Bool} (v : Pf Γ (op mul x y z) 0) :
    Pf Γ (number y) 48 ∧ Pf Γ (number z) 72 := by
  cases mul
  · exact guards (x:=x) (F:=AddAdvance.run x y z) (by rw [AddAdvance.runDepth];decide) v
  · exact guards (x:=x) (F:=MulAdvance.run x y z) (by rw [MulAdvance.runDepth];decide) v

abbrev Table (Γ : List (HF.Formula n)) (mul : Bool) (x U R : Fin n) :=
  Graph Γ (graphTest mul) (fun _ => x) U R

theorem applies {mul : Bool} (h : Table Γ mul x U R) (y z : Fin n) :
    GuardRewrite.Bi Γ (entry R y z) (op mul x y z) K 10000 := by
  have s := opSmall mul x y z
  apply GuardRewrite.Bi.ofProofs
  · let A := entry R y z
    have t := h.map (Force.addContext Γ A)
    have v := t.read (x:=y) (y:=z) (get List.mem_cons_self)
    change Pf (A::Γ) (result (graphTest mul) (fun _ => x) y z) _ at v
    rw [resultEq] at v
    exact v.impI.enlarge (by simp only [price,K,A,depth,AddSeed.entryDepth];omega) (by decide)
  · let A := op mul x y z
    have i := Force.comp (Force.addContext Γ A) (Force.comp
      (Force.addContext _ (number y)) (Force.addContext _ (number z)))
    have v : Pf (A::Γ) A 0 := get List.mem_cons_self
    have d := opGuards v
    change Pf (A::Γ) (op mul x y z) 0 at v
    rw [← resultEq] at v
    have w := (h.map i).write (x:=y) (y:=z) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self) (extra _ (extra _ v))
    exact ((w.inlineProof (extra _ d.2)).inlineProof d.1).impI.enlarge
      (by simp only [price,K,A,depth,AddSeed.entryDepth];omega) (by decide)

theorem withTable (B₀ : Tag.Supplied Γ G s Λ) (mul : Bool)
    (fee : RawSeparate.sepF (clause mul) ∈ Λ) (x : Fin n) (sq : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ R, Table Δ mul (g x) (g (s 2)) R → Pf Δ (rename g Q) d) :
    Pf Γ Q (max d 8193+700) :=
  withGraph B₀ (P:=graphTest mul) (opSmall ..) fee (fun _ => x) sq (fun i R h => body i R h)

end Arithmetic

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

