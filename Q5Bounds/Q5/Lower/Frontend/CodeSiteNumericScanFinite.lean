import Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticCan
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailMax
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPStrict

/-! # One internal numerical bound for a union of two tables

Use numerical trichotomy on the two witnesses of finiteness to choose a
common bound. Only then introduce an arbitrary address of the union.
Whichever table supplied the address, its old strict bound composes
with that table's weak comparison to the chosen maximum. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_ex depth_and)
open Strong (Pf K pad carry ap get extra fit)
open Row.Rejection.Trail (Fits done maximum)
open Row.MP.Witness.Reach (Base)
open DecoderArithmetic.Unpair (before)
open DecoderArithmetic.Values (num)
open private Row.Rejection.Trail.casesOr
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTrailMax
open private Line.rename_ex Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W A B l r i z : Fin n} {Q : HF.Formula n}

theorem renameFinite (f : Fin n → Fin m) (W : Fin n) :
    rename f (finite W) = finite (f W) := by
  rw [finite,Line.rename_ex,Line.rename_and,Line.rename_number,renameContains]
  rfl

theorem finiteIntro (nl : AddSeed.Pf Γ (number l) 0)
    (a : Pf Γ (contains W l) d) : Pf Γ (finite W) (d+36) := by
  have p : Fits Γ (finite W) (d+36) := by
    unfold finite
    refine Fits.some (d:=d+24) l ?_
    rw [Line.rename_and,Line.rename_number,renameContains]
    exact ((done (nl.enlarge (show AddSeed.K ≤ K by decide) le_rfl)).and (done a)).pad
      (by omega)
  exact p (of_decide_eq_true rfl)

theorem withBound (a : Pf Γ (finite W) e) (s : depth Q ≤ 2^245)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l, AddSeed.Pf Δ (number l) 0 → Pf Δ (contains (f W) l) 0 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (max d e + 100) := by
  let N := number (0 : Fin (n+1))
  let H := contains W.succ 0
  let P := andF N H
  let Θ := P :: Γ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ P) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N::Θ) H))
  have h : Pf Θ P 0 := get List.mem_cons_self
  have x := use j 0 (AddSeed.get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have c := fit (p:=P) (of_decide_eq_true rfl)
  have t := (x.inlineProof (extra N (h.right c))).inlineProof (h.left c)
  exact pad (a.exE (q:=Q) (p:=P) t (of_decide_eq_true rfl)
    (by unfold price Strong.K; omega)) (by omega)

private theorem weakenBound (E : Base Γ) (a : Pf Γ (contains A l) 0)
    (nl : AddSeed.Pf Γ (number l) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (ni : AddSeed.Pf Γ (number i) 0)
    (le : AddSeed.Pf Γ (before l z) (2^224+4)) :
    Pf (.mem i A :: Γ) (.mem i z) (2^224+70000) := by
  let P := HF.Formula.mem i A
  let R := HF.Formula.mem i l
  have p := (a.allE i).enlarge (max_le le_rfl (fit (of_decide_eq_true rfl))) le_rfl
  rw [rename,Line.rename_number] at p
  have mid : Pf (P::Γ) R 4 :=
    ap (extra P (ap p (ni.enlarge (by decide) le_rfl))) (get (d:=0) List.mem_cons_self)
  have j := Force.comp (Force.addContext Γ P) (Force.addContext _ R)
  have t := Row.MP.Strict.strictWeak (x:=i) (E.facts.map j)
    (num j (AddSeed.pad nl (by decide))) (num j (AddSeed.pad nz (by decide)))
    (AddSeed.get (d:=0) List.mem_cons_self) (AddSeed.extra R (AddSeed.extra P le))
  exact pad ((t.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof mid) (by decide)

abbrev Split (Γ : List (HF.Formula n)) (A B W : Fin n) (d : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ i, AddSeed.Pf Δ (number i) 0 → Pf Δ (.mem i (f W)) 0 →
      Pf Δ (orF (.mem i (f A)) (.mem i (f B))) d

private theorem atMaximum (E : Base Γ) (split : Split Γ A B W d)
    (nl : AddSeed.Pf Γ (number l) 0) (nr : AddSeed.Pf Γ (number r) 0)
    (a : Pf Γ (contains A l) 0) (b : Pf Γ (contains B r) 0)
    (nz : AddSeed.Pf Γ (number z) 0)
    (left : AddSeed.Pf Γ (before l z) (2^224+4))
    (right : AddSeed.Pf Γ (before r z) (2^224+4)) :
    Pf Γ (contains W z) (d+2^224+71000) := by
  let N := number (0 : Fin (n+1))
  let H := HF.Formula.mem 0 W.succ
  have j := Force.comp (Strong.bind Γ N) (Force.addContext _ H)
  have ni : AddSeed.Pf (H::N::Γ.map (rename Fin.succ)) (number 0) 0 :=
    AddSeed.get (.tail _ List.mem_cons_self)
  have t := split j 0 ni (get List.mem_cons_self)
  have aa := carry j a
  have bb := carry j b
  rw [renameContains] at aa bb
  have ac := weakenBound (E.map j) aa (num j nl) (num j nz) ni
    (DecoderArithmetic.Values.carry j left)
  have bc := weakenBound (E.map j) bb (num j nr) (num j nz) ni
    (DecoderArithmetic.Values.carry j right)
  have h := Row.Rejection.Trail.casesOr t ac bc
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad ((done h).imp.imp.all (of_decide_eq_true rfl)) (by omega)

theorem finiteOfBounds (E : Base Γ) (split : Split Γ A B W d)
    (nl : AddSeed.Pf Γ (number l) 0) (nr : AddSeed.Pf Γ (number r) 0)
    (a : Pf Γ (contains A l) 0) (b : Pf Γ (contains B r) 0) :
    Pf Γ (finite W) (d+2^224+85000) := by
  refine pad (maximum (Q:=finite W) (d:=d+2^224+72000) E [l,r] nl ?_
    (of_decide_eq_true rfl) ?_) (by simp only [List.length_cons,List.length_nil]; omega)
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact nl
    · exact nr
  intro Θ j z nz cmp
  have c : Split Θ A B W d := fun k => split (Force.comp j k)
  have aa := carry j a
  have bb := carry j b
  rw [renameContains] at aa bb
  have width : 2^223 * [l,r].length + 4 ≤ 2^224 + 4 := by simp only [List.length_cons,List.length_nil]; decide
  have h := atMaximum (E.map j) c (num j nl) (num j nr) aa bb nz
    (AddSeed.pad (cmp l List.mem_cons_self) width)
    (AddSeed.pad (cmp r (.tail _ List.mem_cons_self)) width)
  exact pad (finiteIntro nz h) (by omega)

theorem finiteOfSplit (E : Base Γ) (split : Split Γ A B W d)
    (a : Pf Γ (finite A) e) (b : Pf Γ (finite B) k) :
    Pf Γ (finite W) (max d (max e k) + 2^225) := by
  refine pad (withBound (Q:=finite W) (d:=max d k+2^224+86000) a
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f j l nl t
  rw [renameFinite]
  have u := carry j b
  rw [renameFinite] at u
  refine pad (withBound (Q:=finite (f W)) (d:=d+2^224+85000) u
    (of_decide_eq_true rfl) ?_) (by omega)
  intro r Ξ g h z nz v
  rw [renameFinite]
  have aa := carry h t
  rw [renameContains] at aa
  exact finiteOfBounds ((E.map j).map h) (d:=d)
    (fun y => split (Force.comp (Force.comp j h) y)) (num h nl) nz aa v

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
