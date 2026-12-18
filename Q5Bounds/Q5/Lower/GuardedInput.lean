import Q5Bounds.Q5.Lower.GuardedNumeral
import Q5Bounds.Q5.Lower.Reduction

/-!
# Specialising a guarded numerical theorem

A single proof handles all guarded input codes. Its client supplies
heredity of the input code. After the proof returns, the client retains
the output's original heredity receipt, then applies an arithmetic
implication at the returned witness. This preserves the actual output
number and makes no assumption about its size.
-/
namespace Q5Bounds.Q5.Lower.GuardedInput

open LaverWA0 MoveLive Clock GuardedNumeral
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Value env)
open MovePullFunding (Base)
open NumericalEndpoint (translate standardModel)

local notation "tab" => Q5Bounds.tables

abbrev Relation := Formula language [.num,.num] []

private def insert : Substitution language [.num] [] [.num,.num] [] :=
  .map (fun i => by cases i with | here => exact .bvar .here | there i => cases i)
    (fun i => nomatch i)

def output (R : Relation) : Formula language [.num] [] :=
  .existsE .num ((guard.substitute insert).conj R)

def statement (R : Relation) : Sentence language :=
  .forallE .num (guard.imp (output R))

def grade (d z : Nat) := cutCost d (6*z+18)

def width (R : Relation) (p : Matrix) :=
  max (formulaRank (statement R)) (formulaRank (translate p)) + 12

private abbrev pair (m n z : Nat) : Tuple m [.num,.num] := cons (.number n) (atNum m z)

/-- Standard numerical semantics with the output in the newest slot. -/
def holds (R : Relation) (n z : Nat) :=
  R.satisfies (numericalEnv (pair 0 n z) (empty 0))

variable {m V n z d rank child : Nat} {s : Base m V}
    {E : Evidence m V} {p : Matrix} {R : Relation} {v k : Cell}
    {j : Fin (V+1)} {source : Op}

private theorem holds_iff :
    R.satisfies (numericalEnv (pair m n z) (empty m)) ↔ holds R n z := by
  unfold holds
  apply Iff.of_eq
  apply congrArg (fun e => R.satisfies e)
  apply Env.ext
  · intro _ i
    cases i with
    | here => rfl
    | there i => cases i with | here => rfl | there i => cases i
  · intro _ i
    cases i

private theorem guard_conv :
    Conv tab (read (guard.substitute insert) (pair m n z) (empty m)) (rawType m n) := by
  apply read_subst
  · exact ⟨(fun i => by cases i with | here => rfl | there i => cases i),
      fun i => nomatch i⟩
  · apply Env.ext
    · intro _ i
      cases i with | here => rfl | there i => cases i
    · intro _ i
      cases i

abbrev sourceTy (m : Nat) (R : Relation) := read (statement R) (empty m) (empty m)
private abbrev outputTy (m : Nat) (R : Relation) (z : Nat) := read (output R) (atNum m z) (empty m)
private def form (p : Matrix) : Formula language [.num] [] := translate p
private abbrev methodTy (m : Nat) (R : Relation) (z : Nat) :=
  Ty.arr (rawType m z) (outputTy m R z)
private abbrev right (m : Nat) (p : Matrix) (n : Nat) := read (form p) (atNum m n) (empty m)
private abbrev left (m : Nat) (R : Relation) (n z : Nat) := read R (pair m n z) (empty m)

private theorem imply (hp : RawEndpoint.Bounded p) (ar : Arithmetic R)
    (sound : ∀ n, holds R n z → witnessed p n) :
    Positive (.arr (left m R n z) (right m p n)) := by
  have ap : Arithmetic (form p) := MoveDynamicNumericalExit.translatedArithmetic p hp.arithmetic
  unfold Positive left right
  rw [verdict,verdict_read R ar,verdict_read (form p) ap]
  exact fun h => (standardAt p n).mpr (sound n (holds_iff.mp h))

private theorem resultFixed : Fixed tab (result m (translate p)) := by
  intro fs
  unfold result
  rw [read_map,nilMap]

private theorem sourceFixed : Fixed tab (sourceTy m R) := by
  intro fs
  unfold sourceTy
  rw [read_map,nilMap]

private theorem outputFixed : Fixed tab (outputTy m R z) := by
  intro fs
  unfold outputTy
  rw [read_map,numMap,nilMap]

private theorem methodFixed : Fixed tab (methodTy m R z) := by
  intro fs
  unfold methodTy
  rw [Ty.map,guardFixed tab z fs,outputFixed fs]

private theorem rightFixed : Fixed tab (right m p n) := by
  intro fs
  unfold right
  rw [read_map,numMap,nilMap]

private theorem leftFixed : Fixed tab (left m R n z) := by
  intro fs
  unfold left pair
  rw [read_map,cons_map,numMap,nilMap]
  rfl

/-- The receiver keeps the very same guard and witness. -/
private def relay : Op :=
  .alloc (.shuffle [1,0] 2 (.join (.wrap (.call 1 [0])))) [0,2] (.grant (.call 0 [3,1]))

private theorem relay_ok {u : Cell}
    (hp : RawEndpoint.Bounded p) (ar : Arithmetic R)
    (sound : ∀ n, holds R n z → witnessed p n)
    (wide : width R p ≤ V) (keep : Keeps tab E) (money : Reserve tab 3 s)
    (her : E s (rawType m n) u) (proof : E s (left m R n z) v)
    (caller : E s (.kont (result m (translate p))) k) :
    Checked tab Only E s relay [u,v,k] := by
  have height : (Ty.kont (right m p n)).rank ≤ V := by
    unfold right
    rw [Ty.rank,read_rank]
    change formulaRank (translate p) + 1 ≤ V
    unfold width at wide
    omega
  refine install (S := .kont (right m p n))
    (caps := [(rawType m n,u),(.kont (result m (translate p)),k)]) (L := 0) (R := 0)
    money height trivial keep rfl ?_ ?_ ?_
  · intro label known
    simp only [List.mem_cons,List.not_mem_nil,or_false] at known
    rcases known with rfl | rfl
    · exact her
    · exact caller
  · intro fs w G _ _ _ caps args input
    have guardProof : G w ((rawType m n).map tab fs) u := caps _ (List.mem_cons_self ..)
    have ret : G w ((Ty.kont (result m (translate p))).map tab fs) k :=
      caps _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    rw [guardFixed tab n fs] at guardProof
    rw [contFixed resultFixed fs] at ret
    rw [contFixed rightFixed fs] at input
    cases input with
    | @ret _ a yes =>
      refine Checked.shuffle (ys := [u,a]) rfl (Checked.join guardProof yes ?_)
      intro H _ added both
      refine Checked.wrap (p := .conj guard (translate p)) (β := empty m) (σ := empty m)
        (.number n) trivial both ?_
      intro I _ old witness
      exact Checked.call rfl rfl (old _ _ _ (added _ _ _ ret)) (.ret witness)
  · intro a w G _ rows _ _ old _ cont
    have now := carried keep proof rows
    rw [leftFixed [a]] at now
    refine Checked.grant (imply (m := m) (n := n) hp ar sound) ?_
    intro H _ added arrow
    exact .call rfl rfl arrow (.imp (added _ _ _ (old _ _ _ now)) (added _ _ _ cont))

private def receive : Op := .openWitness (.fields relay)

private theorem receive_ok
    (hp : RawEndpoint.Bounded p) (ar : Arithmetic R)
    (sound : ∀ n, holds R n z → witnessed p n)
    (wide : width R p ≤ V) (money : Reserve tab 3 s)
    (proof : E s (outputTy m R z) v) (caller : E s (.kont (result m (translate p))) k) :
    Checked tab Only E s receive [v,k] := by
  refine Checked.openWitness (p := .conj (guard.substitute insert) R)
    (β := atNum m z) (σ := empty m) proof ?_
  intro G _ old y b _ input
  cases y with
  | number n =>
    refine Checked.fields (S := read (guard.substitute insert) (pair m n z) (empty m))
      (T := left m R n z) input ?_
    intro H keep added _ _ guardProof good
    exact relay_ok hp ar sound wide keep money (keep.convert guardProof guard_conv) good
      (added _ _ _ (old _ _ _ caller))

private theorem applyAfter {T S : Ty m} {L B : Nat} {body tail : Op}
    (tfix : Fixed tab T) (wide : (Ty.kont T).rank ≤ V)
    (keep : Keeps tab E) (money : Reserve tab (cutCost L B) s)
    (proof : E s S v) (sfix : Fixed tab S)
    (caller : E s (.kont (result m (translate p))) k)
    (body_ok : ∀ w (G : Evidence m V), Reserve tab B w → Keeps tab G →
      ∀ b, G w T b → G w (.kont (result m (translate p))) k →
      Checked tab Only G w body [b,k])
    (tail_ok : ∀ w (G : Evidence m V), Reserve tab L w → Keeps tab G →
      ∀ a, G w (.kont T) a → G w S v → Checked tab Only G w tail [a,v,k]) :
    Checked tab Only E s (.alloc body [1] tail) [v,k] := by
  refine install (S := .kont T) (caps := [(.kont (result m (translate p)),k)])
    money wide trivial keep rfl ?_ ?_ ?_
  · intro label known
    obtain rfl := List.mem_singleton.mp known
    exact caller
  · intro fs w G fund stable _ caps args input
    have cont : G w ((Ty.kont (result m (translate p))).map tab fs) k :=
      caps _ (List.mem_singleton_self _)
    rw [contFixed resultFixed fs] at cont
    rw [contFixed tfix fs] at input
    cases input with
    | ret r => exact body_ok w G fund stable _ r cont
  · intro a w G fund rows _ stable old _ cont
    have now := carried keep proof rows
    rw [sfix [a]] at now
    exact tail_ok w G fund stable _ cont (old _ _ _ now)

private def supplyInput (z : Nat) : Op :=
  .alloc receive [1] (.alloc (hereditary z) [] (.call 2 [0,1]))

private theorem supplyInput_ok
    (hp : RawEndpoint.Bounded p) (ar : Arithmetic R)
    (sound : ∀ n, holds R n z → witnessed p n)
    (wide : width R p ≤ V) (keep : Keeps tab E) (money : Reserve tab (6*z+15) s)
    (proof : E s (methodTy m R z) v) (caller : E s (.kont (result m (translate p))) k) :
    Checked tab Only E s (supplyInput z) [v,k] := by
  have height : (Ty.kont (outputTy m R z)).rank ≤ V := by
    unfold outputTy
    rw [Ty.rank,read_rank]
    unfold width statement at wide
    rw [formulaRank,formulaRank] at wide
    omega
  have lo : 12 ≤ V := by unfold width at wide; omega
  refine applyAfter (L := 6*z+12) (B := 3) outputFixed height keep
    (money.shorten (by unfold cutCost; omega)) proof methodFixed caller ?_ ?_
  · intro w G fund _ _ r c
    exact receive_ok hp ar sound wide fund r c
  · intro w G fund stable a c r
    refine install (S := rawType m z) (caps := []) (L := 0) (R := 6*z+9)
      (fund.shorten (by unfold cutCost; omega))
      (le_trans (by decide : 11 ≤ 12) lo) trivial stable rfl (by simp) ?_ ?_
    · intro fs u H paid good _ _ args input
      rw [guardFixed tab z fs] at input
      simpa [cells] using hereditary_ok lo paid good input
    · intro b u H _ rows _ _ old _ h
      have f := carried stable r rows
      have k' := carried stable c rows
      rw [methodFixed [b]] at f
      rw [contFixed outputFixed [b]] at k'
      exact .call rfl rfl (old _ _ _ f) (.imp h (old _ _ _ k'))

private def specialise (z : Nat) : Op := .alloc (supplyInput z) [1] (.call 1 [0])

private theorem specialise_ok
    (hp : RawEndpoint.Bounded p) (ar : Arithmetic R)
    (sound : ∀ n, holds R n z → witnessed p n)
    (wide : width R p ≤ V) (keep : Keeps tab E) (money : Reserve tab (6*z+18) s)
    (proof : E s (sourceTy m R) v) (caller : E s (.kont (result m (translate p))) k) :
    Checked tab Only E s (specialise z) [v,k] := by
  have height : (Ty.kont (methodTy m R z)).rank ≤ V := by
    change (Ty.kont (read (guard.imp (output R)) (atNum m z) (empty m))).rank ≤ V
    rw [Ty.rank,read_rank]
    unfold width statement at wide
    rw [formulaRank] at wide
    omega
  refine applyAfter (L := 0) (B := 6*z+15) methodFixed height keep
    (money.shorten (by unfold cutCost; omega)) proof sourceFixed caller ?_ ?_
  · intro w G fund stable _ r c
    exact supplyInput_ok hp ar sound wide stable fund r c
  · intro w G _ _ a c r
    exact .call rfl rfl r (.spec (.number z) trivial c)

/-- The service length is fixed by the complete client, while only the
producer's own execution grade d is required at its entry. -/
def Producer (R : Relation) (V d rank child length : Nat)
    (j : Fin (V+1)) (source : Op) : Prop :=
  ∀ (m : Nat) (s : Base m V) (E : Evidence m V),
    Keeps tab E → Reserve tab d s → Services tab s j rank child length →
    ∀ k, E s (.kont (sourceTy m R)) k → Checked tab Only E s source [k]

def link (z : Nat) (source : Op) : Op :=
  .alloc (specialise z) [0] (.shuffle [0] 2 source)

/-- A proof of the whole guarded statement is enough. Neither its code
nor its service protocol needs to know the numerical output. -/
theorem programAt
    (hp : RawEndpoint.Bounded p) (ar : Arithmetic R)
    (sound : ∀ n, holds R n z → witnessed p n)
    (wide : width R p ≤ V)
    (produce : Producer R V d rank child (cutCost (grade d z) 18) j source) :
    ProgramAt p V (grade d z) rank child j (link z source) := by
  intro m s E keep money supply k caller
  have high : (Ty.kont (sourceTy m R)).rank ≤ V := by
    unfold sourceTy
    rw [Ty.rank,read_rank]
    unfold width at wide
    omega
  refine install (S := .kont (sourceTy m R)) (caps := [(.kont (result m (translate p)),k)])
    (L := d) (R := 6*z+18) money high trivial keep rfl ?_ ?_ ?_
  · intro label known
    obtain rfl := List.mem_singleton.mp known
    exact caller
  · intro fs w G fund stable _ caps args input
    have cont : G w ((Ty.kont (result m (translate p))).map tab fs) k :=
      caps _ (List.mem_singleton_self _)
    rw [contFixed resultFixed fs] at cont
    rw [contFixed sourceFixed fs] at input
    cases input with
    | ret r => exact specialise_ok hp ar sound wide stable fund r cont
  · intro _ w G fund rows _ stable _ a cont
    exact .shuffle (ys := [a]) rfl (produce m w G stable fund (supply.keep rows) a cont)

end Q5Bounds.Q5.Lower.GuardedInput
