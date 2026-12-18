import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflProp
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflDecode
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUse

/-! # Inversion of the atomic syntax inside a satisfaction diagram

Membership encodes terms as a terminated list. Equality uses a direct
pair. Both comparisons are forced by the outer label and cancellation
of each successive pair in the corresponding parse.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms
local notation "memAt" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
variable {op : Nat} {h w i' j' : Fin n}

structure Atomic (Γ : List (HF.Formula n)) (op : Nat) (a i j : Fin n) : Prop where
  parent : Pf Γ (number a) 512
  left : Pf Γ (number i) 512
  right : Pf Γ (number j) 512
  code : ∃ h r p, Pf Γ (numeralF h op) 0 ∧ Pf Γ (pairF h r a) 0 ∧ Pf Γ (pairF i p r) 0 ∧
    (if op = 2 then ∃ o, Pf Γ (numeralF o 0) 0 ∧ Pf Γ (pairF j o p) 0 else p = j)

theorem Atomic.map (H : Atomic Γ op a i j) (e : Force.extend g Γ Δ) :
    Atomic Δ op (g a) (g i) (g j) := by
  obtain ⟨h,r,p,ht,out,inn,e'⟩ := H.code
  refine ⟨MP.numMap e H.parent,MP.numMap e H.left,MP.numMap e H.right,g h,g r,g p,
    mapLit e ht,mapPair e out,mapPair e inn,?_⟩
  by_cases v : op = 2 <;> simp only [v,↓reduceIte] at e' ⊢
  · obtain ⟨o,s,t⟩ := e'
    exact ⟨g o,mapLit e s,mapPair e t⟩
  · exact congrArg g e'

theorem Atomic.label (H : Atomic Γ op a i j) (C : MP.Context Γ U) (hk : op ≤ 28) :
    Gate.Label Γ U a op := by
  obtain ⟨h,r,_,ht,out,_⟩ := H.code
  exact Gate.Label.ofPair C (pad ht (by decide)) (pad out (by decide)) hk

theorem Atomic.shape (H : Atomic Γ 3 a i j) (C : MP.Context Γ U) :
    Equal.Shape Γ U a i j := by
  obtain ⟨h,r,p,ht,out,inn,e⟩ := H.code
  have w : p = j := e
  exact ⟨C,h,r,ht,out,w ▸ inn⟩

theorem Atomic.address (H : Atomic Γ 2 a i j) :
    ∃ h r o w, Address Γ 2 a i j o h r w ∧ Pf Γ (numeralF o 0) 0 := by
  obtain ⟨h,r,p,ht,out,inn,e⟩ := H.code
  rw [if_pos rfl] at e
  obtain ⟨o,s,t⟩ := e
  exact ⟨h,r,o,p,⟨pad ht (by decide),pad out (by decide),pad inn (by decide),
    pad t (by decide)⟩,s⟩

private theorem Atomic.finish (H : Atomic Γ 2 a i j) (C : MP.Context Γ U)
    (p : Pf Γ (pairF y v w) 48) (q : Pf Γ (MP.Tag.binary 2 a x w) 48) :
    Pf Γ (andF (.eq x i) (.eq y j)) (2^226) := by
  let P := pairF y v w
  have ext := Force.addContext Γ P
  obtain ⟨h,r,o,u,known,_⟩ := H.address
  have u : Pf (P::Γ) (andF (.eq x i) (.eq y j)) (2^226-64) := by
    refine pad (openCode (e:=2^225+24) (p:=andF (.eq x i) (.eq y j))
      (by decide) (extra P q) (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ g e h' r' l t m'
    have found : Address Δ 2 (g a) (g x) (g y) (g v) h' r' (g w) :=
      ⟨l,t,m',mapPair e (get List.mem_cons_self)⟩
    have f := Force.comp ext e
    obtain ⟨fi,fj,_⟩ := found.equal (known.map f) (C.map f)
    rw [Line.rename_and,rename,rename]
    exact fi.andI fj (of_decide_eq_true rfl)
  exact pad (u.inlineProof p) (by decide)

theorem Atomic.memIdentify (H : Atomic Γ 2 a i j) (C : MP.Context Γ U) :
    Move Γ (memAt a x y) (andF (.eq x i) (.eq y j)) (2^226+2+54+54) := by
  unfold Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  refine Move.eliminate (Move.eliminate ?_)
  intro sp sq
  let P := andF (numeralF 1 0) (andF (pairF y.succ.succ 1 0)
    (MP.Tag.binary 2 a.succ.succ x.succ.succ 0))
  let Θ := Γ.map (rename Fin.succ)
  have j' : Force.extend Fin.succ Γ Θ := fun _ h => List.mem_map_of_mem h
  have e := Force.comp j' (Strong.bind Θ P)
  obtain ⟨_,u,_,sm⟩ := MP.parts (get (Γ:=P::Θ.map (rename Fin.succ))
    (p:=P) (d:=0) List.mem_cons_self) sp
  obtain ⟨l,r,_⟩ := MP.parts u sm
  rw [Line.rename_comp,Line.rename_and,rename,rename] at sq ⊢
  exact Recognize.close sp sq ((H.map e).finish (C.map e) l r)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
