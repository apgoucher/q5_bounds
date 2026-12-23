import Q5Bounds.Q5.Lower.Frontend.CodeFinish
import Q5Bounds.Q5.Lower.Frontend.CodeRootOpen
import Q5Bounds.Q5.Lower.Frontend.CodeReturnCheck
import Q5Bounds.Q5.Lower.Frontend.CodeForceApply

/-! # Price of reading the forced search result directly

The arithmetic conversion is requested only after the proof at the
root has been used to obtain the forced positive test. Its input is
the original number, regardless of the two witnesses chosen when
opening the request.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open Line.Ground (atNames rowCost)
open GraphKit (depth_rename)
open private Finish.unpack from Q5Bounds.Q5.Lower.Frontend.CodeFinish
open private condRank floor splice from Q5Bounds.Q5.Lower.Frontend.CodeForcedFinish
open private covers from Q5Bounds.Q5.Lower.Frontend.CodeForceVerify
open private price_attached small spend from Q5Bounds.Q5.Lower.Frontend.CodeForceApply

variable {k b : Nat}

private abbrev lifted : Form Env :=
  Telescope.lift (Telescope.lift conclusion [.num,.num]) fields

private theorem liftedRank : formulaRank lifted ≤ 28 := by
  rw [lifted,Telescope.rank_lift,Telescope.rank_lift]
  exact Answer.answer_rank

private theorem budgetPair {x : Nat} (a : 3000 ≤ k) (b : x ≤ 100) :
    max (x + 302) (k+24+2*11+2)+6 ≤ k+54 := by omega

private theorem du : CodeChecks.opened.length ≤ 100 := by
  simp only [CodeChecks.opened, CodeChecks.clauses, List.length_append, List.length_map,
    context, Uniform.General.context, List.length_cons, liftHyps, Q5Bounds.Frontend.assumptions]
  decide +kernel

private theorem release {F : Ctx} {Γ : Assumptions F} (d : Γ.length ≤ 100)
    (z : Variable F Kind.num) (q : Form F) (r : formulaRank q ≤ 28)
    (P : Form (fields ++ ([.num,.num] ++ F))) (lo : 3000 ≤ k) (p : formulaRank P ≤ k)
    (setup : Deduction (Root.pair (number (.there .here)) (number .here) (number (.there (.there z))) ::
      Telescope.extend Γ [.num,.num]) (Telescope.witnesses ([.num,.num] ++ F) fields P) k k)
    (row : Deduction (P :: Telescope.extend
      (Root.pair (number (.there .here)) (number .here) (number (.there (.there z))) ::
        Telescope.extend Γ [.num,.num]) fields)
        (Telescope.lift (Telescope.lift q [.num,.num]) fields) (k+12) (k+24)) :
    Deduction Γ q (k+54) (k+54) := by
  have hr : formulaRank (Telescope.lift q [.num,.num]) + 1 ≤ k+12 := by
    rw [Telescope.rank_lift]
    exact (Nat.add_le_add_right r 1).trans (((by decide : 28+1 ≤ 3000).trans lo).trans
      (Nat.le_add_right k 12))
  have inner := Telescope.consume _ hr fields P (p.trans (Nat.le_add_right k 12))
    (setup.enlarge (Nat.le_add_right k 12) (Nat.le_add_right k 24)) row
  have outer := Root.openPair (Γ:=Γ) z q
    (Nat.le_add_left 16 k : 16 ≤ k+16)
    ((Nat.add_le_add_right r 1).trans (((by decide : 28+1 ≤ 3000).trans lo).trans
      (Nat.le_add_right k 16))) inner
  exact outer.enlarge (Nat.add_le_add_left (by decide : 20 ≤ 54) k) (budgetPair lo d)

/-- Charge the decoder and discharge its local assumptions. The
arithmetic readout can have arbitrary internal structure. -/
theorem finishLifted (B : HF.Formula 1) (law : Form Env)
    (depth : GraphKit.depth B ≤ b) (room : rowCost b ≤ k)
    (rank : formulaRank law ≤ k)
    (setup : Deduction start (request B law) k k)
    (verify : Deduction (localΓ B law) (sound B) k k)
    (output : Deduction (given B law) (Telescope.lift (Telescope.lift conclusion [.num,.num]) fields)
      (k+4) (k+14)) :
    Deduction context conclusion (k+68) (k+68) := by
  have lo := floor room
  have h : formulaRank condition ≤ k := condRank.trans ((by decide : 512 ≤ 3000).trans lo)
  have c : formulaRank (check B) ≤ k := (Line.Ground.ranks8 depth η).1.trans room
  have p : formulaRank (packet B law) ≤ k := max_le h (max_le rank c)
  have r := Answer.answer_rank
  have q := liftedRank.trans ((by decide : 28 ≤ 3000).trans lo)
  have a := accepted B law depth room verify
  have u : formulaRank target ≤ k := (Line.Ground.ranks8 depth η).2.2.trans room
  have hit := splice lo (le_refl 100) u liftedRank a
    (output.enlarge le_rfl (Nat.add_le_add_right (Nat.le_max_left (k+2) (100+585)) 12))
  have row := Finish.unpack (Γ:=Telescope.extend start fields) (k:=k+8)
    (h:=condition) (l:=law) (v:=check B) (q:=lifted)
    (h.trans (Nat.le_add_right k 8)) (rank.trans (Nat.le_add_right k 8))
    (c.trans (Nat.le_add_right k 8)) (q.trans (Nat.le_add_right k 8)) hit
  have i : max 41 (k+54) + 14 ≤ k+68 := by
    exact Nat.add_le_add_right (max_le ((by decide : 41 ≤ 54).trans (Nat.le_add_left 54 k)) le_rfl) 14
  have body := release du .here conclusion r (packet B law) lo p setup row
  exact (CodeChecks.discharge (k:=k+54) body).enlarge i i

/-- The positive name has already been obtained by forcing modus
ponens. Convert just that assertion in the extended proof context. -/
theorem fromProgressLifted (links : Form Env) (rank : formulaRank links + 2 ≤ 2^256)
    (setup : Deduction start (request Line.acceptable (laws (attached links))) (2^256) (2^256))
    (localStep : Deduction (localΓ Line.acceptable (laws (attached links)))
      (step Line.acceptable) (2^256) (2^256+19))
    (output : Deduction (returned links) (Telescope.lift (Telescope.lift conclusion [.num,.num]) fields)
      (2^256+4) (2^256+6)) :
    Deduction context conclusion (2^256 + 101) (2^256 + 101) := by
  have low : 520 ≤ 2^256 := by decide
  have cap := price_attached rank
  have cost := certificate_rank low (covers Line.acceptable_depth) cap
  have test := readLink Line.acceptable Line.Ground.positive links low cost
  have pos : formulaRank (atNames Line.Ground.positive η) + 2 ≤ 2^256 :=
    small (by rw [Line.Ground.positive,depth_rename]; exact Line.check_depth.trans (Nat.le_succ _))
  have v := verify (d:=19) Line.acceptable (attached links) low Line.Ground.paid cost localStep
  have answer := spend (k:=2^256+8) (by decide) (pos.trans (Nat.le_add_right _ _)) liftedRank
    (test.enlarge (Nat.le_add_right _ _) le_rfl) (output.enlarge (by decide) (by decide))
  exact finishLifted Line.acceptable (laws (attached links)) (k:=2^256+33) Line.acceptable_depth
    (by decide) (le_trans (Nat.le_add_right _ 2) (cost.trans (Nat.le_add_right _ _)))
    (setup.enlarge (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (v.enlarge (Nat.le_add_right _ _) le_rfl)
    (answer.enlarge (by decide) (by decide))

/-- If the number guard itself is available, no owner of the
numeral is needed. The bound on the search is quantified locally. -/
theorem fromProgressGuarded (links : Form Env) (rank : formulaRank links + 2 ≤ 2^256)
    (setup : Deduction start (request Line.acceptable (laws (attached links))) (2^256) (2^256))
    (localStep : Deduction (localΓ Line.acceptable (laws (attached links)))
      (step Line.acceptable) (2^256) (2^256+19))
    (output : Deduction (returned links) (ReturnCheck.guarded z) (2^256) (2^256)) :
    Deduction context conclusion (2^256 + 101) (2^256 + 101) := by
  apply fromProgressLifted links rank setup localStep
  exact (ReturnCheck.applyOutput (Δ:=returned links) params (by decide : 32 ≤ 2^256) output).enlarge
    le_rfl (by decide)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
