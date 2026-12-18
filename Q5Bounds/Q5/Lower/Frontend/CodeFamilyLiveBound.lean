import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBounds
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBase

/-! # Membership of the tag set in the final name domain

The tag separation bounds every member of U by L. Since κ ∈ t,
the lower level L therefore suffices to put U itself in the final
level M. Adjoin U to the value set S₀. Once this enlarged set is
clean for the actual carrier, it witnesses the family clause for U.
The carrier description from the same site supplies the outer witness.
Apply the reverse direction of the name-set description and discharge
the fresh set by existential elimination. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Force (Pf Site named get pad ap carry)
open Order.Compose (Goal done sub inOfMem)
open CheckSeparation
open private NameChild.clean NameChild.family NameChild.carrier NameChild.certified
    NameChild.renFamily NameChild.renCarrier NameChild.atName
  from Q5Bounds.Q5.Lower.Frontend.CodeNameChild
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {W κ L t M S₀ U S : Fin n}

private theorem tagSubset (tags : Pf Γ (describe .tags L S₀ S₀ U) 0) :
    Pf Γ (sub U L) 57 := by
  let i := Order.added (HF.Formula.mem 0 U.succ) Γ
  have e := takeBound (x:=0) (carryDescription i tags) (get (d:=0) List.mem_cons_self)
  exact (done e).imp.all (of_decide_eq_true rfl)

theorem liveFromClean (a : FamilySite.Data Γ w W κ L t M)
    (tags : Pf Γ (describe .tags L S₀ S₀ U) 0)
    (mem : Pf Γ (.mem U S) 27) (cl : Pf Γ (NameChild.clean w.carrier S) d) :
    Pf Γ (named w U) (max d (2^120)+1500) := by
  have i := CheckRank.subsetIn a.low a.high a.rise (tagSubset tags)
  have l := inOfMem a.high.lev i
  have h := (NameChild.atName a.names U).right
  have fam : Goal Γ (NameChild.family U w.carrier) (max 27 d+36) := by
    refine Goal.witness (P:=andF (.mem U.succ 0) (NameChild.clean w.carrier.succ 0)) S ?_
    rw [Line.rename_and]
    exact (done mem).leftRight (done cl)
  have witness : Goal Γ (NameChild.certified U t) (max 0 (max 27 d+36)+36) := by
    refine Goal.witness (P:=andF (NameChild.carrier 0 t.succ) (NameChild.family U.succ 0))
      w.carrier ?_
    rw [Line.rename_and,NameChild.renCarrier,NameChild.renFamily]
    exact (done a.carrier).leftRight fam
  have ok := ((done l).leftRight witness) h.assume.size
  exact pad (ap h.pf ok) (by omega)

theorem liveAtAdjoin (k : Laws Γ) (a : FamilySite.Data Γ w W κ L t M)
    (tags : Pf Γ (describe .tags L S₀ S₀ U) 0)
    (cl : Pf (Graph.adjoin S₀.succ U.succ 0 :: Γ.map (rename Fin.succ))
      (NameChild.clean w.carrier.succ 0) (2^243+2^231)) :
    Pf Γ (named w U) (2^243+2^232) := by
  let P := Graph.adjoin S₀.succ U.succ 0
  let i := Order.added P Γ
  have adj : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m := Graph.newMember (k.nums.eq.map i) adj
  have l := liveFromClean (a.map i) (carryDescription i tags) m cl
  have e := Graph.adjoinExists k.nums.eq k.pair k.unions S₀ U
  exact pad (e.exE (q:=named w U) l (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.Family
end
