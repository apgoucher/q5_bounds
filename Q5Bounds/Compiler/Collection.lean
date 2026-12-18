import Q5Bounds.Compiler.Allocation

/-! Collection for a fixed registered relation. The first argument
and the witness can both arrive after the cutoff was issued. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within Obj env rename obj)
open MovePullFunding (Base)
open MoveEntryReserve (idle)
open MoveLiveNest (guardAt IsSmallAt)

local notation "tab" => Q5Bounds.tables

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {c u : Raw F}
    {B : BinaryDesc F} {m V : Nat} {s t : Base m V} {E : Evidence m V}
    {σ : Tuple m F} {y : Obj m} {v k : Cell}

private def duo (y a : Obj m) : Tuple m [.raw,.raw] := cons y (cons a (empty m))

private theorem readWitness (B : BinaryDesc F) (u : Raw F) (hu : valueTerm u = true)
    (σ : Tuple m F) (y : Obj m) :
    Conv tab (read (atWitness B u) (empty m) (cons y σ))
      (read B (duo y (raw σ u)) σ) := by
  unfold atWitness
  apply read_subst
  · refine ⟨?_,fun _ => rfl⟩
    intro i j
    cases j with
    | here => rfl
    | there j =>
      cases j with
      | here => exact clearLift _ hu Kind.raw
      | there k => cases k
  · refine Env.ext ?_ (fun _ => rfl)
    intro i j
    cases j with
    | here => rfl
    | there j =>
      cases j with
      | here => exact raw_lift σ y u
      | there k => cases k

/-- Specialize the registered template on the actual proof field.
Every occurrence of the two arguments receives the same substitution. -/
theorem collectProof {q : MoveEntryDecoder.VectorAt m V} {r a : Nat}
    (hu : valueTerm u = true) (keep : Keeps tab E)
    (mark : IsSmallAt V (raw σ u) (raw σ c)) (hit : guardAt V (raw σ c) = some (q 0))
    (strong : MoveLiveNest.Strong tab q r s a) (le : formulaRank B ≤ r)
    (owner : Within (s.coords 0) (raw σ c)) (align : Agrees V σ B a)
    (sentRows : MoveEntryPort.Rows tab [MoveReserve.rebase tab m [a] a] s t (r+1))
    (fixed : rename tab [MoveReserve.rebase tab m [a] a] y = y)
    (value : E s (read (atWitness B u) (empty m) (cons y σ)) v) :
    E t (read (atWitness B u) (empty m) (cons y ((space m F).act [a] σ))) v := by
  let f := [a]
  let g := [MoveReserve.rebase tab m [a] a]
  have first := (MoveLiveNest.small_iff hit).mp mark
  have fg : rename tab g (raw σ u) = raw σ u := by
    apply first.fix
    rw [MoveDecodedReserve.signatureAfter [a] a (q 0) strong.crit]
    exact (MoveLiveNest.guardAt_live (V := V) (c := raw σ c) owner hit).le.trans (by rw [strong.row 0 (Nat.zero_le _)]; exact le_rfl)
  have ff : raw ((space m F).act f σ) u = raw σ u :=
    (raw_move σ f u).trans (first.fix a strong.crit.ge)
  have same : Eq (α := Tuple m [.raw,.raw]) ((env tab m _).act g (duo y (raw σ u)))
      (duo y (raw σ u)) := by
    funext i j
    cases j with
    | here => exact fixed
    | there j =>
      cases j with
      | here => exact fg
      | there k => cases k
  have typed := keep.convert value (readWitness B u hu σ y)
  have sent := keep.move (t := t) (fs := g) typed (by rw [read_rank]; exact fun i hi => sentRows i (by omega))
  rw [read_map,same] at sent
  have used := align _ E t v keep sent
  have cv := readWitness B u hu ((space m F).act f σ) y
  rw [ff] at cv
  exact keep.convert used cv.symm

end LaverWA0.MoveLive.Source
