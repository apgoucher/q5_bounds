import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicData
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryAtom
import Q5Bounds.Q5.Lower.Frontend.CodeRowPropBind
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround

/-! # Instantiating the reflexivity matrix at a term value

Tag 26 reads the same term register twice. One row of the term table
therefore supplies both values in the atomic diagram. The parser
supplies the two pair equations at the actual formula address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open private Line.rename_number Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {X Y Z W a t r x v : Fin n}
  {f : Fin 17 → Fin n}

namespace Refl

def witnesses (f : Fin 17 → Fin n) (x v : Fin n) : Fin 18 → Fin n :=
  Fin.cases x (Fin.cases x (Fin.cases x (Fin.cases x (Fin.cases x (Fin.cases x
    (Fin.cases v (Fin.cases v (f ∘ up 7))))))))

theorem inherited (f : Fin 17 → Fin n) (x v : Fin n) :
    witnesses f x v ∘ up 8 = f ∘ up 7 := by
  funext i
  rfl

private theorem eqMap {m : Nat} (ρ : Fin m → Fin n) (s : Fin 6 → Fin m) (a σ x v : Fin m) :
    rename ρ (Quantified.eqTest s a σ x v) =
      Quantified.eqTest (ρ ∘ s) (ρ a) (ρ σ) (ρ x) (ρ v) := by
  unfold Quantified.eqTest
  rw [Line.rename_comp]
  apply congrArg (fun g => rename g _)
  refine funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl ?_))))
  exact fun j => congrFun (SetArithmetic.three_map ρ σ a (s 4)) j

private theorem termMap {m : Nat} (ρ : Fin m → Fin n) (s : Fin 6 → Fin m) (σ x v : Fin m) :
    rename ρ (Quantified.term s σ x v) =
      Quantified.term (ρ ∘ s) (ρ σ) (ρ x) (ρ v) := rfl

private theorem testMap {m : Nat} (ρ : Fin m → Fin n) (s : Fin 6 → Fin m) (a σ x v : Fin m) :
    rename ρ (Quantified.reflTest s a σ x v) =
      Quantified.reflTest (ρ ∘ s) (ρ a) (ρ σ) (ρ x) (ρ v) := by
  simp only [Quantified.reflTest,Line.rename_and,Line.rename_number,rename,
    Order.renameEntry,Children.answer,Line.rename_comp,Decoder.four_map,termMap,eqMap]
  rfl

theorem matrixMap (f : Fin 17 → Fin n) (x v : Fin n) :
    rename (witnesses f x v) (Quantified.matrix 6) =
      Quantified.reflTest (f ∘ site) (f 10) (f 9) x v := by
  rw [Quantified.matrix,testMap]
  have h : witnesses f x v ∘ Quantified.ambient = f ∘ site := by
    funext i
    rfl
  rw [h]
  rfl

theorem parse (h : Read Γ X Y Z W (Pattern.logical 26) a) :
    ∃ t r, Pf Γ (number X) 0 ∧ Pf Γ (numeralF t 3) 0 ∧
      Pf Γ (pairF t r a) 0 ∧ Pf Γ (pairF X X r) 0 := by
  change Read Γ X Y Z W (.node (.lit 3) (.node .x .x)) a at h
  cases h with
  | pair _ _ out hl hr =>
    cases hl with
    | lit tag =>
      cases hr with
      | pair nx _ inner l r =>
        cases l
        cases r
        exact ⟨_,_,nx,tag,out,inner⟩

open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

private theorem fourth {ρ : Fin 5 → Fin n} (h : Pf Γ (rename ρ Line.bookF) 0) :
    Pf Γ (rename (two (ρ 1) (ρ 3)) Line.termsF) 96 := by
  have b := (depth_rename ρ _).le.trans Line.book_depth
  unfold Line.bookF at h b
  simp only [Line.rename_and] at h b
  obtain ⟨_,u,s⟩ := Quantified.separate h b
  obtain ⟨_,w,t⟩ := Quantified.separate u s
  obtain ⟨_,a,c⟩ := Quantified.separate w t
  have d := (Quantified.separate a c).1
  rw [Line.rename_comp,SetArithmetic.two_map] at d
  exact d

theorem terms (e : Force.extend f seeded Γ) :
    Pf Γ (rename (two (f (site 2)) (f (site 4))) Line.termsF) 8192 := by
  have b := fourth (ρ:=Atomic.five (site 1) (site 2) (site 3) (site 4) (site 5))
    (atRow (rowOf lookupLaws)).valid
  have h := carry e (Strong.extra _ b)
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  exact pad h (by decide)

theorem atValue (e : Force.extend f seeded Γ)
    (nx : Pf Γ (number x) 0) (tag : Pf Γ (numeralF t 3) 0)
    (outer : Pf Γ (pairF t r (f 10)) 0) (inner : Pf Γ (pairF x x r) 0)
    (val : Pf Γ (tripleF (f (site 4)) x (f 9) v) 0) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 6))) (2^234) := by
  let ρ := witnesses f x v
  have A := lookupBase.map e
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have na := MP.numMap e rootNum
  have u := Gate.atom (D:=f (site 3)) A (decoderGround.map e) live na
    (Or.inr rfl) tag outer
  have j := u.right (fit (by
    simp only [depth_and,depth,MP.satDepth,DecoderLookup.entryDepth]
    decide))
  have b := Gate.eqTest (f ∘ site) (f 9) v tag outer inner
  have refl : Pf Γ (Quantified.reflexive n) 0 := get A.eq.r
  have out : Build Γ (rename ρ (Quantified.matrix 6)) Strong.K (2^233+168) := by
    rw [matrixMap]
    unfold Quantified.reflTest Children.answer
    rw [MP.satAt]
    exact (done live).and ((done na).and ((done nx).and ((done val).and
      ((done b).and ((done refl).and (done j))))))
  have bound := (Quantified.checkedMatrix 6 (by decide)).bound
  have c : price (rename ρ (Quantified.matrix 6)) ≤ Strong.K := by
    rw [price,depth_rename]
    unfold Strong.K
    omega
  have h := Quantified.introMatrix 6 (by decide) ρ (out c)
  rw [inherited] at h
  exact pad h (by decide)

theorem fromTotal (h : Read Γ X Y Z W (Pattern.logical 26) (f 10))
    (e : Force.extend f seeded Γ)
    (val : Pf Γ (ex (tripleF (f (site 4)).succ X.succ (f 9).succ 0)) (2^232)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 6))) (2^235) := by
  obtain ⟨t,r,nx,tag,outer,inner⟩ := parse h
  let P := tripleF (f (site 4)).succ X.succ (f 9).succ 0
  let q := rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 6))
  let i := Strong.bind Γ P
  have body : Pf (P :: Γ.map (rename Fin.succ)) (rename Fin.succ q) (2^234) := by
    unfold q
    rw [Line.rename_comp]
    exact atValue (f:=Fin.succ ∘ f) (v:=0) (Force.comp e i) (MP.numMap i nx)
      (MP.Tag.mapLit i tag) (MP.Tag.mapPair i outer) (MP.Tag.mapPair i inner)
      (get List.mem_cons_self)
  have sm : price q + 64 ≤ Strong.K := by
    have b := (Children.Solves.bindSlotsAt (s:=placement) (a:=3) (σ:=2) (b:=950) (d:=600) 8
      (Quantified.checkedMatrix 6 (by decide)) (by decide)).bound
    unfold q
    rw [price,depth_rename]
    unfold Strong.K
    omega
  exact pad (val.exE (p:=P) (q:=q) body (of_decide_eq_true rfl) sm) (by decide)

end Refl
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
