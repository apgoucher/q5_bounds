import Q5Bounds.Q5.Lower.Frontend.CodeMixedFire

/-! # Consistency of the two full conditions at one common test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open Order.Compose (up unpack evalAt stepCarry build)
open Order.Compose.Joint (trigger)
open Q5Bounds.Frontend.SetProof.Order (history renameHistory)

private theorem agrees (h : Pf Γ (consistentF g x z τ s) (2^145))
    (l : Pf Γ (fires g x τ s i u) (2^231)) (r : Pf Γ (fires g x τ s i v) (2^231)) :
    Pf Γ (.eq u v) (2^231+6) := by
  have p := ((Hit.mk h (Order.Compose.small (dep_con g x z τ s))).atSlot i).atSlot u
  exact pad (((p.left.ap l).atSlot v).ap r).pf (by decide)

/-- The branch is selected once for both outputs, at their common index. -/
theorem compare (st : Stays Γ b p t q r) (lt : Pf Γ (.mem τ b) 0)
    (co : Pf Γ (coordinateF τ) 0) (cv : Pf Γ (cover q t z) 256)
    (h : Pf Γ (consistentF g q q τ s) (2^145)) (k : Pf Γ (consistentF g t r τ s) (2^145))
    (l : Pf Γ (fires g z τ s i u) 0) (j : Pf Γ (fires g z τ s i v) 0) :
    Pf Γ (.eq u v) (2^231+26) := by
  let A := used p t τ i
  let B := Force.N A
  have em : Hit Γ (orF A B) 2 := by
    have w : depth (orF A B) ≤ 430 := by
      simp only [A,B,Force.N,Switch.orDepth,depth,usedDepth]; decide
    exact ⟨(done (get (d:=0) (u:=B) (Γ:=B :: Γ) List.mem_cons_self)).imp w,w⟩
  refine Decide.Graph.casesOr (R:=.eq u v) (e:=2^231+6) (j:=2^231+6) em (of_decide_eq_true rfl) ?_ ?_
  · have a : Pf (A :: Γ) A 0 := get List.mem_cons_self
    have f : Stays (A :: Γ) b p t q r := Stays.map st (plusHyp Γ A)
    exact agrees (extra A k)
      (toRefinement f (extra A lt) (extra A co) a (extra A cv) (extra A k) (extra A l))
      (toRefinement f (extra A lt) (extra A co) a (extra A cv) (extra A k) (extra A j))
  · have no : Pf (B :: Γ) B 0 := get List.mem_cons_self
    exact agrees (extra B h) (toImage no (extra B cv) (extra B l))
      (toImage no (extra B cv) (extra B j))

theorem consistent (st : Stays Γ b p t q r) (lt : Pf Γ (.mem τ b) 0)
    (co : Pf Γ (coordinateF τ) 0) (cv : Pf Γ (cover q t z) 256)
    (h : Pf Γ (consistentF g q q τ s) (2^145)) (k : Pf Γ (consistentF g t r τ s) (2^145)) :
    Pf Γ (consistentF g z z τ s) (2^232) := by
  let A := fires g.succ.succ z.succ.succ τ.succ.succ s.succ.succ 1 0
  let B := fires g.succ.succ.succ z.succ.succ.succ τ.succ.succ.succ s.succ.succ.succ 2 0
  let Ω := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have e := comp (up Γ) (added A (Γ.map (rename Fin.succ)))
  have f := added B (A :: Ω)
  have j := comp e f
  have cc := carry j co
  have l := carry j h
  have u := carry j k
  rw [renCoord] at cc
  rw [renCons] at l u
  have z' := compare (s:=s.succ.succ.succ) (i:=2) (u:=1) (v:=0) (z:=z.succ.succ.succ)
    (Stays.map st j) (carry j lt) cc (carry j cv) l u
    (carry f (get (d:=0) (u:=A) List.mem_cons_self)) (get List.mem_cons_self)
  have idA : Goal Ω (A.imp A) 2 := (done (get (d:=0) List.mem_cons_self)).imp
  exact pad (((done z').imp.all.imp.leftRight idA).all.all
    (Order.Compose.small (dep_con g z z τ s))) (by decide)

theorem diagonal (st : Stays Γ b p t q r) (ground : Ground Γ)
    (hist : Pf Γ (history g b) 0) (qq : Pf Γ (stepF g b q q) 0)
    (tr : Pf Γ (stepF g b t r) 0)
    (l : Pf Γ (Order.Compose.sub q z) 256) (u : Pf Γ (Order.Compose.sub t z) 256)
    (cv : Pf Γ (cover q t z) 256) (raw : Pf Γ (Order.Compose.raw z) (2^180))
    (rank : Pf Γ (inLevelF z b) (2^180)) : Pf Γ (stepF g b z z) (2^232+86) := by
  refine Order.Compose.build (g:=g) (s:=b) (x:=z) (y:=z) (d:=2^232) (pad rank (by decide)) (pad rank (by decide)) (pad raw (by decide)) ?_
  intro m Δ f j τ s lt co act
  have hi := carry j hist
  rw [renameHistory] at hi
  have q' := stepCarry j qq
  have t' := stepCarry j tr
  have a := Order.Compose.unpack q'
  have y := trigger (ground.map j) hi a.left.pf lt co a.right.right.left (carry j l) act
  have v := trigger (ground.map j) hi a.left.pf lt co (Order.Compose.unpack t').right.right.left (carry j u) act
  exact consistent (Stays.map st j) lt co (carry j cv)
    (pad (evalAt q' lt co y) (by decide)) (pad (evalAt t' lt co v) (by decide))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
