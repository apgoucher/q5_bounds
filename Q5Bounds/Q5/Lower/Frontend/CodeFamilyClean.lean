import Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanValue
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanTag
import Q5Bounds.Q5.Lower.Frontend.CodeNameChild

/-! # A clean family for the check of the number set

For z ∈ S the adjunction law gives two cases. If z ∈ S₀, then each
member of z is a tag of a member of S₀ by the first row of a check
graph and coverage. If z = U, transport membership along this equality
and use the defining tag filter on U. Thus either case supplies the
same tag property. For an entry of z, apply that property to the pair
witness and compare the two descriptions of that pair. This gives both
clauses required by the name test. Generalize over z and the coordinates.

The case split adds 20 to the old-family proof. Reading the tag and
opening the entry add 96 more. The binders cost another 16. Including
the old-family argument the height fits C+584, where C is the coverage
height 2^243 + 2^225.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt pad get ap carry comp)
open Order.Compose (Hit Goal done)
open CheckSeparation
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {W L S₀ U S t y z c : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open private NameChild.clean from Q5Bounds.Q5.Lower.Frontend.CodeNameChild

theorem CleanValues.atAdjoin (h : CleanValues Γ W L S₀)
    (tags : Pf Γ (describe .tags L S₀ S₀ U) 0) (aj : Pf Γ (Graph.adjoin S₀ U S) 0)
    (m : Pf Γ (.mem z S) 0) (inZ : Pf Γ (.mem t z) 24) :
    Pf Γ (tagged S₀ t) (FamilyGraph.C + 472) := by
  have split := (Graph.atAdjoin aj z).left.ap m
  have left : Pf (.mem z S₀ :: Γ) (tagged S₀ t) (FamilyGraph.C + 452) := by
    have i : Force.extend id Γ (.mem z S₀ :: Γ) := Atoms.EqLogic.keep (fun _ w => .tail _ w)
    exact (h.map i).taggedOf (get List.mem_cons_self) (Order.extra _ inZ)
  have right : Pf (.eq z U :: Γ) (tagged S₀ t) 106 := by
    have v : Pf (.eq z U :: Γ) (.mem t U) 81 :=
      (h.eq.push _).move (get List.mem_cons_self) (pad (Order.extra _ inZ) (by decide))
    exact takeTest (Order.extra _ tags) v
  exact Graph.casesOr split ((taggedDepth ..).le.trans (by decide)) left right

theorem CleanValues.atEntry (h : CleanValues Γ W L S₀)
    (tags : Pf Γ (describe .tags L S₀ S₀ U) 0) (aj : Pf Γ (Graph.adjoin S₀ U S) 0)
    (m : Pf Γ (.mem z S) 0) (u : Pf Γ (entry z y c) 0) (C : Fin n) :
    Pf Γ (entryClauses C S y c) (FamilyGraph.C + 568) := by
  let P := andF (ordered y.succ c.succ 0) (.mem 0 z.succ)
  have i := Order.added P Γ
  have q := Hit.mk u ((Graph.entDepth ..).trans (by decide))
  have j := Graph.mapAdjoin i aj
  have t' := (h.map i).atAdjoin (carryDescription i tags) j (z:=z.succ)
    (carry i m) q.opened.right.pf
  have p := cleanOfTagged (h.eq.map i) C.succ j t' q.opened.left.pf
  exact q.elim (e:=FamilyGraph.C+520) (done p) (of_decide_eq_true rfl)

/-- Adjoining the tag set to the numerical checks gives a clean family. -/
theorem clean (s : Laws Γ) (num : Pf Γ (numbers W) 48)
    (cov : Pf Γ (covered W L) (2^243+2^225))
    (values : Pf Γ (describe .values L W W S₀) 0)
    (tags : Pf Γ (describe .tags L S₀ S₀ U) 0)
    (aj : Pf Γ (Graph.adjoin S₀ U S) 0) (C : Fin n) :
    Pf Γ (NameChild.clean C S) (2^243+2^231) := by
  have h : CleanValues Γ W L S₀ := ⟨s.nums.eq,pad num (by decide),cov,values⟩
  let P := HF.Formula.mem 0 S.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  let Ξ := entry (2 : Fin (n+3)) 1 0 :: Θ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j : Force.extend Fin.succ Δ Θ := fun _ w => List.mem_map_of_mem w
  have k : Force.extend Fin.succ Θ Ξ := fun _ w => .tail _ (List.mem_map_of_mem w)
  have f := comp i (comp j k)
  have m : Pf Ξ (.mem 2 S.succ.succ.succ) 0 :=
    carry (comp j k) (get (u:=P) List.mem_cons_self)
  have p := (h.map f).atEntry (carryDescription f tags) (Graph.mapAdjoin f aj)
    m (y:=1) (c:=0) (get List.mem_cons_self) C.succ.succ.succ
  have goal : Goal Γ (NameChild.clean C S) (FamilyGraph.C+584) :=
    (done p).imp.all.all.imp.all
  exact pad (goal (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.Family
end
