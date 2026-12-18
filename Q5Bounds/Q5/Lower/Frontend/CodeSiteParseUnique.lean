import Q5Bounds.Q5.Lower.Frontend.CodeSiteParseConflict

/-! # Cancellation on a singleton path

If a second point was marked, cancelling the contribution of the first
point would leave the second modulus dividing one. The two address
bounds needed by cancellation are precisely those in the mark tests.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get ap pad extra fit room carry bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open Row.MP.Witness.Reach.Pure
open Row.Rejection.Probe.Logic.Finite (notOne)
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_prod Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private DecoderArithmetic.Path.multipleMap DecoderArithmetic.Path.boundMap
  DecoderArithmetic.Path.outputMap from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen
variable {D t r w : Fin n}

open Row.MP.Witness.Reach (openMul num Scale pull)
open DecoderArithmetic.Path (bound divides output factor)

private theorem productFails (A : Base Γ) (src : Pf Γ (modulus a M D) 24)
    (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 48)
    (nv : Pf Γ (number v) 512) (one : Pf Γ (numeralF v 1) 24)
    (nx : Pf Γ (number x) 24) (mul : Pf Γ (prodF D x v) 2000) : Pf Γ .bot (2000+2^231) := by
  let rows := [modulus a M D, DecoderArithmetic.Path.multiple l M, number v, numeralF v 1,
    number x, prodF D x v]
  have e : Force.extend id Γ (rows ++ Γ) :=
    fun z hz => List.mem_append_right _ (Force.sameContext Γ z hz)
  have slot (j : Fin 6) : AddSeed.Pf (rows ++ Γ) (rows.get j) 0 :=
    AddSeed.get (List.mem_append_left Γ (List.get_mem rows j))
  have t := noDivision (a:=a) (M:=M) (D:=D) (l:=l) (v:=v) (x:=x) (A.map e)
    (slot 0) (slot 1) (slot 2) (slot 3) (slot 4) (slot 5)
  refine t.supplyAll (show AddSeed.K ≤ Strong.K by decide) ?_
  simp only [rows,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨pad src (by decide), pad multi (by decide), pad nv (by decide), pad one (by decide),
    pad nx (by decide), mul, fun _ hz => get hz⟩

private theorem dividesOne (A : Base Γ) (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 48)
    (nv : Pf Γ (number v) 512) (one : Pf Γ (numeralF v 1) 24)
    (h : Pf Γ (divides a M v) (2^234)) : Pf Γ .bot (2^234+48) := by
  let Q := factor a.succ M.succ v.succ
  let Δ := Q :: Γ.map (rename Fin.succ)
  let k := bind Γ Q
  have w : Pf Δ Q 0 := get List.mem_cons_self
  have s := divSize a M v
  have c : price Q ≤ Strong.K := by
    change depth (ex Q) ≤ 1200 at s
    rw [depth_ex] at s
    exact fit (by omega)
  refine h.exE (p:=Q) (q:=.bot) (e:=2^232) ?_
    (room (s.trans (by decide))) (of_decide_eq_true rfl)
  refine pad (openMul (p:=.bot) (x:=0) (a:=a.succ) (M:=M.succ) (v:=v.succ)
    (e:=2000+2^231) (A.map k) (w.right c) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Θ g j D mark mul
  have u := Force.comp k j
  have e := carry u multi
  have o := carry u one
  rw [DecoderArithmetic.Path.multipleMap] at e
  rw [Line.rename_num] at o
  exact productFails (A.map u) mark e (num u nv) o (num j (w.left c)) mul

theorem uniqueMark (A : Base Γ) (nr : Pf Γ (number r) 0) (nl : Pf Γ (number l) 0)
    (nM : Pf Γ (number M) 0) (nw : Pf Γ (number w) 0)
    (br : Pf Γ (bound r l) 0) (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 0)
    (out : Pf Γ (output r M w) 0) (na : Pf Γ (number a) 0)
    (ba : Pf Γ (bound a l) 0) (hit : Pf Γ (divides a M w) 0) :
    Pf Γ (.eq a r) (2^235) := by
  let N := (HF.Formula.eq a r).imp .bot
  let Q := andF (numeralF 0 1) (factor r.succ M.succ w.succ)
  let Δ := Q :: (N::Γ).map (rename Fin.succ)
  have t : Pf Δ Q 0 := get List.mem_cons_self
  have s := Values.outputSize r M w
  have c : price Q ≤ Strong.K := by
    change depth (ex Q) ≤ 2060 at s
    rw [depth_ex] at s
    exact fit (by omega)
  let k := bind (N::Γ) Q
  let h := Force.comp (Force.addContext Γ N) k
  let E := A.map h
  have i := t.right c
  have j : price (factor r.succ M.succ w.succ) ≤ Strong.K := by
    unfold Q at c
    rw [price,depth_and] at c
    unfold price
    omega
  have boundR := carry h br
  have boundA := carry h ba
  have mult := carry h multi
  have div := carry h hit
  rw [DecoderArithmetic.Path.boundMap] at boundR boundA
  rw [DecoderArithmetic.Path.multipleMap] at mult
  rw [divMap] at div
  have pack : Scale Δ r.succ M.succ 0 w.succ :=
    ⟨E,num h (pad nr (by decide)),num h (pad nM (by decide)),pad (i.left j) (by decide),
      num h (pad nw (by decide)),i.right j⟩
  have ne : Pf Δ ((HF.Formula.eq a.succ r.succ).imp .bot) 256 :=
    carry k (get (p:=N) List.mem_cons_self)
  have d := pull pack (num h (pad nl (by decide))) (pad mult (by decide))
    (pad boundR (by decide)) (num h (pad na (by decide))) (pad boundA (by decide))
    ne (pad div (by decide))
  have bad := dividesOne E (pad mult (by decide)) pack.nv (t.left c) d
  have z := (extra N out).exE (p:=Q) (q:=.bot) bad
    (room (s.trans (by decide))) (of_decide_eq_true rfl)
  exact z.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
