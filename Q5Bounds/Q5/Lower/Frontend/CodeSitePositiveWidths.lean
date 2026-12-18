import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonForced
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRoom
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingValues
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagUnit

/-! # Choosing the two radii for the comparison rows

The guard for the syntax row uses 1+x, while the match row uses
(0+x)+b. Each radius strictly bounds the row arguments and its tested
sum. A maximum over the named registers works even if x=b=0.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (nextNumber maximum)
open Row.Rejection.Probe.Logic.Special
open DecoderArithmetic.Values (num carry)
open DecoderArithmetic.Unpair (before plusMap)
open Source.Forcing.Arithmetic.Test (numeralF)
open Strong (Pf pad)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Row.Rejection.Trail.install from Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRoom
variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula m)} {g : Fin n → Fin m} {x z b o : Fin n}

private theorem five (A : Base Γ) (xs : List (Fin n)) (nz : AddSeed.Pf Γ (number z) 0)
    (nums : ∀ v ∈ xs, AddSeed.Pf Γ (number v) 0) (len : xs.length ≤ 5)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ R, AddSeed.Pf Δ (number R) 0 → (∀ v ∈ xs, AddSeed.Pf Δ (.mem (g v) R) 0) →
      Pf Δ .bot d) : Pf Γ .bot (d+2^229) := by
  refine pad (maximum (d:=d+5*2^226+1000) (Q:=.bot) A xs nz nums
    (of_decide_eq_true rfl) ?_) (by omega)
  intro Λ j w nw h
  refine nextNumber (Q:=.bot) (d:=d+5*2^226) (A.map j) nw (of_decide_eq_true rfl) ?_
  intro m Θ f k r nr t
  have b : ∀ y ∈ xs.map f, AddSeed.Pf Θ (.mem y r) (2^226) := by
    intro y i
    obtain ⟨v,q,rfl⟩ := List.mem_map.mp i
    have a : AddSeed.Pf Θ (before (f v) (f w)) (2^223*xs.length+4) := carry k (h v q)
    exact AddSeed.pad (AddSeed.ap (AddAdvance.successorTest (AddSeed.pad t (by decide)) (f v)).2 a)
      (by omega)
  refine pad (Row.Rejection.Trail.install (Q:=.bot) (d:=d) _ b ?_) (by rw [List.length_map];omega)
  intro Ξ l u
  exact use (Force.comp (Force.comp j k) l) r (num l nr)
    (fun v hv => u (f v) (List.mem_map_of_mem hv))

private theorem withOne (A : Base Γ) (nz : AddSeed.Pf Γ (number z) 0)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ o, AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (numeralF o 1) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+1100) := by
  refine pad (nextNumber (Q:=.bot) (d:=d+60) A nz (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f j o no step
  have e := carry j zero
  rw [Line.rename_num] at e
  have q := Row.Rejection.Flag.unitTest (e.enlarge (by decide) le_rfl)
    (step.enlarge (by decide) (by decide))
  let P := numeralF o 1
  let t := Force.addContext Δ P
  have h := use (Force.comp j t) o (AddSeed.extra P no) (AddSeed.get List.mem_cons_self)
  exact pad (h.inlineProof q) (by omega)

theorem withValidGuard (A : Base Γ) (nz : AddSeed.Pf Γ (number z) 0)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0) (nx : AddSeed.Pf Γ (number x) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ o R I, AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (number R) 0 →
      AddSeed.Pf Δ (number I) 0 → AddSeed.Pf Δ (numeralF o 1) 0 →
      AddSeed.Pf Δ (plus o (f x) I) 0 → AddSeed.Pf Δ (.mem I R) 0 →
      AddSeed.Pf Δ (.mem (f x) R) 0 → AddSeed.Pf Δ (.mem o R) 0 →
      AddSeed.Pf Δ (.mem (f z) R) 0 → Pf Δ .bot d) : Pf Γ .bot (d+2^230) := by
  refine pad (withOne (d:=d+2^229+3300) A nz zero ?_) (by omega)
  intro m Δ f e o no one
  refine Counter.add (d:=d+2^229) (A.map e) (AddSeed.pad no (by decide))
    (AddSeed.pad (num e nx) (by decide)) ?_
  intro Θ j ni sum
  have k := Force.comp e j
  refine five (d:=d) (A.map k) [0,(f x).succ,o.succ,(f z).succ] ni ?_
    (of_decide_eq_true rfl) ?_
  · simp only [List.forall_mem_cons]
    exact ⟨ni,num j (num e nx),num j no,num j (num e nz),by simp⟩
  intro l Ξ g r R nr low
  have t := carry (Force.comp j r) one
  rw [Line.rename_num] at t
  exact use (Force.comp k r) (g o.succ) R (g 0) (num r (num j no)) nr (num r ni)
    t (plusMap r sum) (low _ List.mem_cons_self) (low _ (.tail _ List.mem_cons_self))
    (low _ (.tail _ (.tail _ List.mem_cons_self))) (low _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem withMatchingGuard (A : Base Γ) (nz : AddSeed.Pf Γ (number z) 0)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0) (nx : AddSeed.Pf Γ (number x) 0)
    (nb : AddSeed.Pf Γ (number b) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ o R I J, AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (number R) 0 →
      AddSeed.Pf Δ (number I) 0 → AddSeed.Pf Δ (number J) 0 → AddSeed.Pf Δ (numeralF o 1) 0 →
      Counter.Span Δ R (f z) I J (f x) (f b) → AddSeed.Pf Δ (.mem o R) 0 →
      AddSeed.Pf Δ (.mem (f z) R) 0 → AddSeed.Pf Δ (.mem (f x) R) 0 →
      AddSeed.Pf Δ (.mem (f b) R) 0 → Pf Δ .bot d) : Pf Γ .bot (d+2^230) := by
  refine pad (withOne (d:=d+2^229+3300+3300) A nz zero ?_) (by omega)
  intro m Δ f e o no one
  refine Counter.add (d:=d+2^229+3300) (A.map e) (AddSeed.pad (num e nz) (by decide))
    (AddSeed.pad (num e nx) (by decide)) ?_
  intro Θ j ni sum
  have k := Force.comp e j
  refine Counter.add (d:=d+2^229) (A.map k) (AddSeed.pad ni (by decide))
    (AddSeed.pad (num k nb) (by decide)) ?_
  intro Λ h nj plusB
  have l := Force.comp k h
  refine five (d:=d) (A.map l)
    [0,o.succ.succ,(f z).succ.succ,(f x).succ.succ,(f b).succ.succ] nj ?_
    (of_decide_eq_true rfl) ?_
  · simp only [List.forall_mem_cons]
    exact ⟨nj,num h (num j no),num h (num j (num e nz)),num h (num j (num e nx)),num h (num j (num e nb)),by simp⟩
  intro a Ξ g r R nr low
  have p := Force.comp h r
  have q := Force.comp l r
  have s := Force.comp j p
  have t := carry s one
  have v := carry q zero
  rw [Line.rename_num] at t v
  have no' := num s no
  have ni' := num p ni
  have ga := plusMap p sum
  exact use q (g o.succ.succ) R (g (Fin.succ 0)) (g 0) no' nr ni' (num r nj) t
    ⟨AddSeed.pad nr (by decide),AddSeed.pad (num q nz) (by decide),
     AddSeed.pad (num q nx) (by decide),AddSeed.pad (num q nb) (by decide),
     AddSeed.pad ni' (by decide),AddSeed.pad (num r nj) (by decide),
     AddSeed.pad v (by decide),AddSeed.pad ga (by decide),
     AddSeed.pad (plusMap r plusB) (by decide),AddSeed.pad (low _ List.mem_cons_self) (by decide)⟩
    (low _ (.tail _ List.mem_cons_self)) (low _ (.tail _ (.tail _ List.mem_cons_self)))
    (low _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (low _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
