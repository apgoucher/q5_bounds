import Q5Bounds.Q5.Lower.Frontend.ForcingSignedBase
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedTruth
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedLift
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedBinder

/-! Pointwise evaluation of all constructors, including an arbitrary binder over either box. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc

open Q5Bounds.Frontend.SetProof.Order (added extra)

variable {φ ψ σ τ : Fin r → Fin n} {a b : HF.Formula r}
    {t : HF.Formula (r+1)} {χ : Fin (r+1) → Fin n}

theorem Truth.bot (law : Pf Γ (output .bot U A B R) 0) :
    Truth Γ U φ .bot R := by
  intro m k Δ f j box pair x σ low inside rd
  have c := carry j law
  rw [outputMap] at c
  exact (atValue c low).grow (by rw [depth]) (by rw [depth]; omega)

theorem Truth.eq {u v : Fin r} (law : Pf Γ (output .eq U (φ u) (φ v) R) 0) :
    Truth Γ U φ (.eq u v) R := by
  intro m k Δ f j box pair x σ low inside rd
  have c := carry j law
  rw [outputMap] at c
  exact (eqValue box c low (rd u) (rd v)).grow (by rw [depth]) (by rw [depth]; omega)

theorem Truth.mem {u v : Fin r} (law : Pf Γ (output .mem U (φ u) (φ v) R) 0) :
    Truth Γ U φ (.mem u v) R := by
  intro m k Δ f j box pair x σ low inside rd
  have c := carry j law
  rw [outputMap] at c
  exact (memValue box c low (rd u) (rd v)).grow (by rw [depth]) (by rw [depth]; omega)

theorem Truth.imp (l : Truth Γ U φ a A) (r : Truth Γ U φ b B)
    (sm : depth (a.imp b) ≤ 1024) (law : Pf Γ (output .imp U A B R) 0) :
    Truth Γ U φ (a.imp b) R := by
  intro m k Δ f j box pair x σ low inside rd
  rw [depth] at sm
  let s := max (depth a) (depth b)
  have p := (l j box pair x σ low inside rd).grow (b:=128+2*s) (d:=k+2^18*(s+1))
    (by unfold s; omega) (by unfold s; omega)
  have q := (r j box pair x σ low inside rd).grow (b:=128+2*s) (d:=k+2^18*(s+1))
    (by unfold s; omega) (by unfold s; omega)
  have c := carry j law
  rw [outputMap] at c
  have t := chain (p.imp q (by unfold s; omega)) (atValue c low)
    (by unfold s; omega) (by decide)
  rw [rel,depth]
  exact t.grow (by unfold s; omega) (by unfold s; omega)

private theorem under {y : Fin n} (child : Truth Γ U χ t A) (sm : depth t ≤ 1024)
    (fst : Pf Γ (output .first U U U (χ 0)) 0)
    (ext : Rows Γ .lift U φ (χ ∘ Fin.succ)) (box : Absolute.Box Γ U k)
    (pair : Order.pairLaw n ∈ Γ) (low : Pf Γ (.mem x U) k)
    (inside : ∀ j, Pf Γ (.mem (σ j) U) k) (rd : ∀ j, Reads Γ (φ j) x (σ j) k)
    (ly : Pf Γ (.mem y U) k) :
    Reading Γ (rel t U (Fin.cases y σ)) (point x y A) (128+2*depth t)
      ((k+2^16)+2^18*(depth t+1)+512) := by
  refine throughPair pair ((Measure.relDepth ..).trans (by omega)) (by omega) (by omega) ?_
  intro m Δ f j p o
  rw [relMap]
  have atPair := (box.map j).pair (x:=f y) (y:=f x) (z:=p) (carry j ly) (carry j low) o
  refine child (k:=k+2^16) j ((box.map j).grow (by omega)) (j _ pair)
    p (f ∘ Fin.cases y σ) (Force.pad atPair (by omega)) ?_ ?_
  · intro i
    refine Fin.cases ?_ (fun v => ?_) i
    · exact Force.pad (carry j ly) (by omega)
    · exact Force.pad (carry j (inside v)) (by omega)
  · intro i
    refine Fin.cases ?_ (fun v => ?_) i
    · have u := carry j fst
      rw [outputMap] at u
      exact firstReads (box.map j) (j _ pair) u (carry j low) (carry j ly) o
    · exact liftReads (box.map j) (j _ pair) ((ext.map j) v) (carry j low)
        (carry j ly) o (carry j (inside v)) ((rd v).map j)

theorem Truth.all (child : Truth Γ U χ t A) (sm : depth t ≤ 1024)
    (fst : Pf Γ (output .first U U U (χ 0)) 0)
    (ext : Rows Γ .lift U φ (χ ∘ Fin.succ)) (law : Pf Γ (output .all U A A R) 0) :
    Truth Γ U φ (.all t) R := by
  intro m k Δ f j box pair x σ low inside rd
  let M := HF.Formula.mem 0 (f U).succ
  let v := added M Δ
  let g := Force.comp j v
  have l := carry j law
  rw [outputMap] at l
  have b := carry g fst
  rw [outputMap] at b
  have next := under (φ:=(Fin.succ ∘ f) ∘ φ) (σ:=Fin.succ ∘ σ)
    (x:=x.succ) (y:=0) (child.map g) sm b (ext.map g)
    (box.map v) (v _ pair) (carry v low) (fun z => carry v (inside z))
    (fun z => (rd z).map v) (get List.mem_cons_self)
  have w := sameGuard next rfl (by omega)
  have tr := chain w (atValue l low) (by omega) (by decide)
  rw [depth]
  exact tr.grow (by omega) (by omega)

private theorem buildFor (a : HF.Formula r) :
    ∀ {n d h} {Γ : List (HF.Formula n)} {e H U V},
      Scope Γ e H U V h → ∀ {φ ψ : Fin r → Fin n},
      depth a ≤ 1024 → r + depth a ≤ 2048 →
      (∀ j, Pf Γ (entry e (φ j) (ψ j)) h) →
      (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
        ∀ R R', Pf Δ (entry (f e) R R') h →
          Truth Δ (f U) (f ∘ φ) a R → Truth Δ (f V) (f ∘ ψ) a R' →
          Pf Δ .bot d) →
      Pf Γ .bot (max h d + mass a * 2^34) := by
  induction a with
  | bot =>
    intro n d h Γ e H U V a φ ψ _ _ _ body
    refine Force.pad (withSet (d:=d) a .bot a.linked a.linked ?_) (by rw [mass]; omega)
    intro m Δ f j R R' l p q
    exact body j R R' l (Truth.bot p) (Truth.bot q)
  | eq u v =>
    intro n d h Γ e H U V a φ ψ _ _ links body
    refine Force.pad (withSet (d:=d) a .eq (links u) (links v) ?_) (by rw [mass]; omega)
    intro m Δ f j R R' l p q
    exact body j R R' l (Truth.eq (φ:=f ∘ φ) (u:=u) (v:=v) p)
      (Truth.eq (φ:=f ∘ ψ) (u:=u) (v:=v) q)
  | mem u v =>
    intro n d h Γ e H U V a φ ψ _ _ links body
    refine Force.pad (withSet (d:=d) a .mem (links u) (links v) ?_) (by rw [mass]; omega)
    intro m Δ f j R R' l p q
    exact body j R R' l (Truth.mem (φ:=f ∘ φ) (u:=u) (v:=v) p)
      (Truth.mem (φ:=f ∘ ψ) (u:=u) (v:=v) q)
  | imp l r ih jh =>
    intro n d h Γ e H U V a φ ψ sm bound links body
    have small := sm
    rw [depth] at sm bound
    refine Force.pad (ih (d:=max h d + 2^20 + mass r * 2^34) a
      (by omega) (by omega) links ?_) (by rw [mass]; omega)
    intro m Δ f j X X' left s t
    refine Force.pad (jh (d:=max h d + 2^20) (a.map j) (φ:=f ∘ φ) (ψ:=f ∘ ψ)
      (by omega) (by omega) (fun z => carry j (links z)) ?_) (by omega)
    intro m' Ξ g u Y Y' right w z
    refine withSet (a.map (Force.comp j u)) .imp (carry u left) right ?_
    intro m'' Λ k v R R' link p q
    exact body (Force.comp j (Force.comp u v)) R R' link
      (Truth.imp (s.map (Force.comp u v)) (w.map v) small p)
      (Truth.imp (t.map (Force.comp u v)) (z.map v) small q)
  | @all r l ih =>
    intro n d h Γ e H U V a φ ψ sm bound links body
    rw [depth] at sm bound
    refine Force.pad (withSet (d:=max h d + 2^20 + mass l * 2^34 + r*2^20)
      a .first a.linked a.linked ?_) (by rw [mass]; omega)
    intro m Δ f j X X' first s s'
    refine Force.pad (vector (d:=max h d + 2^20 + mass l * 2^34) (a.map j) .lift
      (σ:=f ∘ φ) (τ:=f ∘ ψ) (fun z => carry j (links z)) ?_) (by omega)
    intro m' Ξ g u Y Y' lift t t'
    refine Force.pad (ih (d:=max h d + 2^20) (a.map (Force.comp j u))
      (φ:=Fin.cases (g X) Y) (ψ:=Fin.cases (g X') Y')
      (by omega) (by omega) (Fin.cases (carry u first) lift) ?_) (by omega)
    intro m'' Λ k v L L' edge child child'
    refine withSet (a.map (Force.comp j (Force.comp u v))) .all edge edge ?_
    intro m₃ Θ k' w R R' link p q
    have o := Force.comp v w
    have i := Force.comp u o
    have b := carry i s
    have b' := carry i s'
    rw [outputMap] at b b'
    exact body (Force.comp j i) R R' link
      (Truth.all (child.map w) (by omega) b (t.map o) p)
      (Truth.all (child'.map w) (by omega) b' (t'.map o) q)

theorem build : Build := by
  intro n m d h Γ e H U V a t
  exact buildFor (d:=d) t a

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
