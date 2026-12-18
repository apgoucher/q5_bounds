import Q5Bounds.Compiler.Witnesses
import Q5Bounds.Q5.Lower.ReserveCut
import Q5Bounds.Q5.Lower.ReserveInstall
import Q5Bounds.Compiler.Collection

/-!
# Direct reflection of witnesses

Both rules immediately deliver a bounded existential. The temporary
reply world needs the rows through the result continuation. It does
not need to allocate a new callback.
-/

namespace Q5Bounds.Q5.Lower

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within Obj env rename obj)
open MovePullFunding (Base)
open MoveLiveNest (guardAt IsSmallAt Strong)
open MoveLive MoveLive.Source

local notation "tab" => Q5Bounds.tables
private abbrev fresh {F : Ctx} : Raw (.raw::F) := .fvar .here

variable {F U : Ctx} {K : Book F} {Γ : Assumptions F} {c u : Raw F}
    {B : BinaryDesc F} {m V : Nat} {s t : Base m V} {E : Evidence m V}
    {σ : Tuple m F} {y : Obj m} {v k : Cell}

def bounded (c : Raw F) (P : Form (.raw::F)) : Form F :=
  ((below fresh (c.weakenFree Kind.raw)).conj P).existsFreeTop Kind.raw

def send : Op := .mark (.join (.wrap (.call 1 [0])))

/-- Project the smallness guard and payload into the same existential.
The reference v is the one that came out of the source existential. -/
private theorem sendWitness {rest : List Cell} {P : Form (.raw::F)}
    (hc : valueTerm c = true)
    (small : IsSmallAt V y (raw σ c)) (owner : Within (s.coords 0) (raw σ c))
    (young : Within (s.coords 0) y)
    (evidence : E s (read P (empty m) (cons y σ)) v)
    (caller : E s (.kont (read (bounded c P) (empty m) σ)) k) :
    Checked tab (fun _ _ => False) E s send (v::k::rest) := by
  let r := below (fresh (F := F)) (c.weakenFree Kind.raw)
  have eq : read r (empty m) (cons y σ) = .small y (raw σ c) := by
    have h := read_below (cons y σ) fresh (c.weakenFree Kind.raw) rfl (clearLift c hc Kind.raw)
    rw [raw_lift] at h
    exact h
  refine Checked.mark small owner ?_
  intro G _ old issued
  rw [← eq] at issued
  refine Checked.join issued (old _ _ _ evidence) ?_
  intro H stable later pair
  have w := stable.convert pair (read_abstract tab (r.conj P) (empty m) σ y).symm
  refine Checked.wrap (p := (r.conj P).abstractFreeTop)
    (β := empty m) (σ := σ) y young w ?_
  intro J _ includeH result
  exact Checked.call rfl rfl (includeH _ _ _ (later _ _ _ (old _ _ _ caller))) (.ret result)

private theorem reflect {rest : List Cell} {P : Form (.raw::F)}
    {a r : Nat} {q : MoveEntryDecoder.VectorAt m V}
    (hc : valueTerm c = true) (owner : Within (s.coords 0) (raw σ c))
    (key : Strong tab q r s a) (hit : guardAt V (raw σ c) = some (q 0))
    (le : formulaRank P ≤ r) (keep : Keeps tab E) (liveY : Within (s.coords 0) y)
    (transfer : ∀ t : Base m V, MoveEntryPort.Rows tab [(tab m).mul a a] s t (r+1) →
      rename tab [(tab m).mul a a] y = y →
      E t (read P (empty m) (cons y ((space m F).act [a] σ))) v)
    (caller : E s (.kont (read (bounded c P) (empty m) σ)) k) :
    Checked tab (fun _ _ => False) E s (.declare send) (v::k::rest) := by
  obtain ⟨w,drop,left,right⟩ := key.relay
  let g := [MoveReserve.rebase tab m [a] a]
  have fixed : rename tab g y = y := by
    apply liveY.fix
    rw [MoveDecodedReserve.signatureAfter [a] a (q 0) key.crit,key.row 0 (Nat.zero_le _)]
    exact le_rfl
  have mark : IsSmallAt V y (raw ((space m F).act [a] σ) c) := by
    refine .inr ⟨s.coords 0,?_,liveY⟩
    rw [raw_move,MoveLiveNest.guardAt_rename,hit,Option.map_some]
    exact congrArg some (key.row 0 (Nat.zero_le _)).symm
  have owns : Within (w.coords 0) (raw ((space m F).act [a] σ) c) := by
    rw [raw_move]
    exact left.live (X := obj tab m) (x := raw σ c) owner
  have here : Within (w.coords 0) y := by
    have fit : Within (w.coords 0) (rename tab g y) := right.live (X := obj tab m) (x := y) liveY
    rwa [fixed] at fit
  have rank : formulaRank (bounded c P) = formulaRank P := by
    have eq := (read_abstract tab
      ((below (fresh (F := F)) (c.weakenFree Kind.raw)).conj P) (empty m) σ y).rank
    rw [read_rank,read_rank] at eq
    change max 0 (formulaRank ((below (fresh (F := F)) (c.weakenFree Kind.raw)).conj P).abstractFreeTop) = _
    rw [eq,formulaRank]
    change max 0 (max 0 (formulaRank P)) = _
    simp
  have moved := keep.move (t := w) (fs := [a]) caller (by
    rw [Ty.rank,read_rank,rank]
    exact fun i hi => left i (hi.trans (Nat.succ_le_succ le)))
  have eq := ((atForm m (bounded c P)).kont).act [a] σ
  change E w (((atForm m (bounded c P)).kont.run σ).map tab [a]) k at moved
  rw [eq] at moved
  exact Checked.advance drop (sendWitness (σ := (space m F).act [a] σ)
    hc mark owns here (transfer w right fixed) moved)

variable {a r : Nat} {q : MoveEntryDecoder.VectorAt m V} {rest : List Cell}

/-- Pull uses localisation of just the old parameters. P can bind
classes and use the free witness any number of times. -/
theorem pull {p : Form (.raw::U)} {ρ : Actual U F}
    (hc : valueTerm c = true) (owner : Within (s.coords 0) (raw σ c))
    (key : Strong tab q r s a) (hit : guardAt V (raw σ c) = some (q 0))
    (le : formulaRank p ≤ r) (keep : Keeps tab E) (liveY : Within (s.coords 0) y)
    (ok : ClearArgs ρ) (support : (env tab m U).live (arguments ρ σ) (q 0))
    (value : E s (read (pullNext p ρ) (empty m) (cons y σ)) v)
    (caller : E s (.kont (read (bounded c (pullNext p ρ)) (empty m) σ)) k) :
    Checked tab (fun _ _ => False) E s (.declare send) (v::k::rest) := by
  have cv := read_next p ρ ok σ y
  have rank := cv.rank
  rw [read_rank,read_rank] at rank
  refine reflect hc owner key hit (rank.le.trans le) keep liveY ?_ caller
  intro w right fixed
  let τ : Tuple m U := arguments ρ σ
  let g := [MoveReserve.rebase tab m [a] a]
  have typed : E s ((atForm m p).run (cons y τ)) v := keep.convert value cv
  have moved := keep.move (t := w) (fs := g) typed (by
    rw [(atForm m p).height (cons y τ)]
    exact fun i hi => right i (hi.trans (le.trans (Nat.le_succ _))))
  have same : Eq (α := Tuple m U) ((space m U).act g τ) (arguments ρ ((space m F).act [a] σ)) := by
    have low := MoveLiveNest.guardAt_live owner hit
    have sig : (q 0).val ≤ FiniteTable.signature m (MoveReserve.rebase tab m [a] a) := by
      rw [MoveDecodedReserve.signatureAfter [a] a (q 0) key.crit]
      exact low.le.trans (by rw [key.row 0 (Nat.zero_le _)]; exact le_rfl)
    exact ((env tab m U).fix support _ sig).trans
      (((env tab m U).fix support a key.crit.ge).symm.trans (arguments_move ρ ok σ [a]).symm)
  have align : Eq (α := (space m (.raw::U)).carrier)
      (@Space.act tab m (space m (.raw::U)) g (cons y τ))
      (cons y (arguments ρ ((space m F).act [a] σ))) := by
    refine (cons_map tab g y τ).trans ?_
    rw [show rename tab g y = y from fixed]
    exact congrArg (fun x : Tuple m U => @cons m _ Kind.raw y x) same
  have used := ((atForm m p).act g (cons y τ)).trans (congrArg (atForm m p).run align)
  exact keep.convert (used ▸ moved : E w ((atForm m p).run (cons y (arguments ρ ((space m F).act [a] σ)))) v) (read_next p ρ ok ((space m F).act [a] σ) y).symm

/-- Collection uses the registered binary template. The first argument
is supplied at the current invocation, and its mark fixes it on both
routes. -/
theorem collect (hc : valueTerm c = true) (hu : valueTerm u = true)
    (owner : Within (s.coords 0) (raw σ c))
    (key : Strong tab q r s a) (hit : guardAt V (raw σ c) = some (q 0))
    (le : formulaRank B ≤ r) (keep : Keeps tab E) (liveY : Within (s.coords 0) y)
    (mark : IsSmallAt V (raw σ u) (raw σ c)) (align : Agrees V σ B a)
    (value : E s (read (atWitness B u) (empty m) (cons y σ)) v)
    (caller : E s (.kont (read (smallWitness c B u) (empty m) σ)) k) :
    Checked tab (fun _ _ => False) E s (.declare send) (v::k::rest) := by
  refine reflect (P := atWitness B u) hc owner key hit ?_ keep liveY
    (fun _ right fixed => collectProof hu keep mark hit key le owner align right fixed value) caller
  have readEq : Conv tab (read (atWitness B u) (empty m) (cons y σ))
      (read B (cons y (cons (raw σ u) (empty m))) σ) := by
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
  have rank := readEq.rank
  rw [read_rank,read_rank] at rank
  exact rank.le.trans le

end Q5Bounds.Q5.Lower
