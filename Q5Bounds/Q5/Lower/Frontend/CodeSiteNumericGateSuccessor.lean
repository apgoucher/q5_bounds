import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstant
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveDomain
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildPair
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastLogic

/-! # Absoluteness of the successor graph and substitution at the head -/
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

open GuardRewrite (Bi)
open SetArithmetic (two)
open Q5Bounds.Choice.Relativize (rel)
open private guarded from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveDomain
open Row.Rejection.Trail.Native (casesAt)

private abbrev succIn (U x y : Fin n) := rel (successor 0 1) U (two x y)

private theorem down (gr : Ground Γ U) (lx : Pf Γ (.mem x U) 0)
    (h : Pf Γ (.mem a x) 0) : Pf Γ (.mem a U) 150 := by
  let R := rename (fun _ => U) Line.regionF
  have v : Construct.Bounds.Region (R::Γ) U :=
    ⟨get List.mem_cons_self,gr.site.eq.push _⟩
  have m := Construct.Bounds.down v (pad (extra R lx) (by decide)) (extra R h)
  exact pad (m.inlineProof gr.site.region) (by decide)

private theorem smallEither (gr : Ground Γ U) (lx : Pf Γ (.mem x U) 0)
    (h : Pf Γ (orF (.mem a x) (.eq a x)) 0) : Pf Γ (.mem a U) 174 := by
  refine casesAt (d:=150) h (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_ ?_
  · exact down (gr.map (Force.addContext Γ _)) (extra _ lx) (get List.mem_cons_self)
  · have e := gr.site.eq.push (.eq a x)
    have f := Order.AtRank.symm (k:=K) (by decide) e (get (d:=0) List.mem_cons_self)
    exact pad (ap (Order.AtRank.mem (by decide) e f
      (Order.AtRank.refl (by decide) e U)) (extra _ lx)) (by decide)

private theorem finitePart (gr : Ground Γ U) (lx : Pf Γ (.mem x U) 0)
    (ly : Pf Γ (.mem y U) 0) (h : Pf Γ (succIn U x y) 0) (a : Fin n) :
    Pf Γ (Superhuge.both (.mem a y) (orF (.mem a x) (.eq a x))) 240 := by
  let P := HF.Formula.mem a y
  let Q := orF (.mem a x) (.eq a x)
  have f : Pf Γ ((HF.Formula.mem a U).imp (Superhuge.both P Q)) 2 :=
    (h.allE a).enlarge (of_decide_eq_true rfl) le_rfl
  have l := down (gr.map (Force.addContext Γ P)) (extra P ly)
    (a:=a) (get List.mem_cons_self)
  have r := smallEither (gr.map (Force.addContext Γ Q)) (extra Q lx)
    (a:=a) (get List.mem_cons_self)
  have x₀ := ap ((ap (extra P f) l).left (of_decide_eq_true rfl))
    (get (d:=0) List.mem_cons_self)
  have y₀ := ap ((ap (extra Q f) r).right (of_decide_eq_true rfl))
    (get (d:=0) List.mem_cons_self)
  exact pad ((x₀.impI.enlarge (of_decide_eq_true rfl) le_rfl).andI
    (y₀.impI.enlarge (of_decide_eq_true rfl) le_rfl) (of_decide_eq_true rfl)) (by decide)

private theorem actual (gr : Ground Γ U) (lx : Pf Γ (.mem x U) 0)
    (ly : Pf Γ (.mem y U) 0) (h : Pf Γ (succIn U x y) 0) :
    Pf Γ (successor x y) 244 := by
  let e : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ i => List.mem_map_of_mem i
  have g := finitePart (gr.map e) (carry e lx) (carry e ly) (carry e h) 0
  exact g.allI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem along (E : Order.EqEnv Γ) (u : Pf Γ (.eq y v) 0)
    (s : Pf Γ (successor x v) 0) : Pf Γ (successor x y) 200 := by
  have t := pad (Order.AtRank.refl (k:=K) (by decide) E x) (show 2 ≤ 5 by decide)
  have a : Order.AtRank.Agree K Γ (two x v) (two x y) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨t,t⟩
    · exact ⟨Order.AtRank.symm (by decide) E u,pad u (by decide)⟩
  have q := Order.AtRank.congr E (successor 0 1) (by rw [AddAdvance.succDepth];decide)
    _ _ a (by decide)
  rw [AddAdvance.succDepth] at q
  exact pad (ap q s) (by decide)

theorem succRel (B : Tag.Supplied Γ G s Λ) (lx : Pf Γ (.mem x (s 2)) 0)
    (ly : Pf Γ (.mem y (s 2)) 0) (suc : Pf Γ (successor x v) 0) :
    Bi Γ (rel (successor 0 1) (s 2) (two x y)) (.eq y v) K (2^235) := by
  apply Bi.ofProofs
  · let L := succIn (s 2) x y
    have q := actual (B.ground.map (Force.addContext Γ L)) (extra _ lx) (extra _ ly)
      (get List.mem_cons_self)
    have eq := AddAdvance.sameSucc ((B.ground.env.push L).push (successor x y))
      (AddSeed.get List.mem_cons_self) (AddSeed.pad
        (AddSeed.extra _ (AddSeed.extra _ (suc.arithmetic (e:=0)))) (by decide))
    exact ((eq.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof q).impI.enlarge
      (of_decide_eq_true rfl) (by decide)
  · let L := HF.Formula.eq y v
    have h := along (B.basis.eq.push L) (get List.mem_cons_self) (extra L suc)
    have t := guarded (p:=Superhuge.both (.mem 0 y.succ) (orF (.mem 0 x.succ) (.eq 0 x.succ)))
      (Γ:=successor x y :: L :: Γ) (s 2) (of_decide_eq_true rfl)
      (get List.mem_cons_self)
    exact (t.inlineProof h).impI.enlarge (of_decide_eq_true rfl) (by decide)

private def witness (U u y : Fin n) :=
  andF (.eq 0 u.succ) (succIn U.succ 0 y.succ)

private theorem choose (E : Order.EqEnv Γ) (lu : Pf Γ (.mem u U) 0) :
    Bi Γ (Least.refuteAll U (witness U u y)) (succIn U u y) K 600 := by
  let P := succIn U u y
  let R := witness U u y
  let Q := HF.Formula.all ((HF.Formula.mem 0 U.succ).imp (R.imp .bot))
  apply Bi.ofProofs
  · let Δ := (P.imp .bot)::(Q.imp .bot)::Γ
    let l := HF.Formula.mem 0 U.succ
    let Θ := R :: l :: Δ.map (rename Fin.succ)
    have e : Order.EqEnv Θ := (((E.push _).push _).next _).push _
    let T := succIn (2 : Fin 3) 0 1
    have h : Pf Θ R 0 := get List.mem_cons_self
    have yx : Pf Θ (.eq 0 u.succ) 24 := h.left (of_decide_eq_true rfl)
    have t : Order.AtRank.Agree K Θ (three 0 y.succ U.succ) (three u.succ y.succ U.succ) 29 := by
      have same (a : Fin (n+1)) := pad (Order.AtRank.refl (k:=K) (by decide) e a)
        (show 2 ≤ 29 by decide)
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
      · exact ⟨pad yx (by decide),Order.AtRank.symm (by decide) e yx⟩
      · exact ⟨same y.succ,same y.succ⟩
      · exact ⟨same U.succ,same U.succ⟩
    have a := Order.AtRank.congr e T (by unfold T;decide +kernel) _ _ t (by decide)
    have b : Pf Θ (rename Fin.succ P) 220 :=
      pad (ap a (h.right (of_decide_eq_true rfl))) (by unfold T;decide +kernel)
    have no : Pf Θ ((rename Fin.succ P).imp .bot) 0 :=
      get (.tail _ (.tail _ List.mem_cons_self))
    have all : Pf Δ Q 230 :=
      (ap no b).impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
    have clash := ap (get (Γ:=Δ) (p:=Q.imp .bot) (d:=0)
      (.tail _ List.mem_cons_self)) all
    exact clash.impI.classical.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · let Δ := Q::P::Γ
    have w := Order.AtRank.refl (k:=K) (by decide) ((E.push P).push Q) u
    have yes : Pf Δ (andF (.eq u u) P) 26 :=
      w.andI (get (d:=0) (.tail _ List.mem_cons_self)) (of_decide_eq_true rfl)
    have t : Pf Δ ((HF.Formula.mem u U).imp ((andF (.eq u u) P).imp .bot)) 2 :=
      ((get (Γ:=Δ) (p:=Q) (d:=0) List.mem_cons_self).allE u).enlarge
        (of_decide_eq_true rfl) le_rfl
    exact (ap (ap t (extra _ (extra _ lu))) yes).impI.impI.enlarge
      (of_decide_eq_true rfl) (by decide)

theorem withHead (B : Tag.Supplied Γ G s Λ) (lu : Pf Γ (.mem u (s 2)) 0)
    (ly : Pf Γ (.mem y (s 2)) 0) (suc : Pf Γ (successor u v) 0) :
    Bi Γ (Least.refuteAll (s 2) (andF (.eq 0 u.succ)
      (rel (successor 0 1) (s 2).succ (two 0 y.succ)))) (.eq y v) K (2^236) := by
  exact (Gate.chain (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (choose (y:=y) B.basis.eq lu) (succRel B lu ly suc)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

