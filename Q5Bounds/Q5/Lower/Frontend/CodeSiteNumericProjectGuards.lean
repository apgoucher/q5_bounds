import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectRoles
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableLiteral

/-! # Arithmetic facts in the exact guard slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open private Line.rename_plus Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m k t d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {c a b h r w x y z u v l i j : Fin n}
  {p q : Policy} {ρ : Fin (1+p.width) → Fin n} {σ : Fin (1+q.width) → Fin n}

def nth : Nat → HF.Formula m → HF.Formula m
  | 0, .imp a _ => a
  | j+1, .imp _ b => nth j b
  | _, q => q

private theorem extract {s : Fin m → Fin n} {P : HF.Formula m}
    (H : assumptions Γ s k P) (r : Nat) (hr : r < k) : Pf Γ (rename s (nth r P)) 0 := by
  induction r generalizing k P with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      cases P with
      | imp a b => exact H.1
      | _ => exact False.elim H
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases P with
      | imp a b => exact ih (k:=k) (P:=b) H.2 (by omega)
      | _ => exact False.elim H

theorem Input.lit (s : Input p Γ ρ) (r : Nat) (x : Fin (1+p.width)) (w : Nat)
    (h : nth r p.body = numeralF x w) (hr : r < p.count := by decide) :
    Pf Γ (numeralF (ρ x) w) 0 := by
  have u := extract s r hr
  rw [h, Line.rename_num] at u
  exact u

theorem Input.node (s : Input p Γ ρ) (r : Nat) (x y z : Fin (1+p.width))
    (h : nth r p.body = pairF x y z) (hr : r < p.count := by decide) :
    Pf Γ (pairF (ρ x) (ρ y) (ρ z)) 0 := by
  have u := extract s r hr
  rw [h, Line.rename_pair] at u
  exact u

theorem Input.sum {f : Fin (1+Policy.tail.width) → Fin n}
    (s : Input .tail Γ f) : Pf Γ (plus (f 7) (f 8) (f 6)) 0 := by
  have t := extract (k:=6) (P:=Policy.tail.body) s 2 (by decide)
  change Pf Γ (rename f (plus 7 8 6)) 0 at t
  rw [Line.rename_plus] at t
  exact t

theorem sameLit (A : Base Γ) (bound : k ≤ 31) (u : Pf Γ (numeralF a k) 0)
    (v : Pf Γ (numeralF b k) 0) : Pf Γ (.eq a b) 70000 := by
  let P := numeralF a k
  let Q := numeralF b k
  have e := Force.comp (Force.addContext Γ P) (Force.addContext _ Q)
  have t := Row.Rejection.Probe.Logic.Special.Counter.literalIdentity (x:=a) (y:=b)
    (A.map e) bound (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have w := t.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  exact pad ((w.inlineProof (extra P v)).inlineProof u) (by omega)

theorem buildPair (A : Base Γ) (ex : Pf Γ (.eq x u) d) (ey : Pf Γ (.eq y v) d)
    (p : Pf Γ (pairF x y c) 0) (q : Pf Γ (pairF u v h) 0) :
    Pf Γ (.eq c h) (2*d+400000) := by
  let P := pairF x y c
  let Q := pairF u v h
  let X := HF.Formula.eq x u
  let Y := HF.Formula.eq y v
  have i := Force.comp (Force.addContext Γ P) (Force.addContext _ Q)
  have j := Force.comp (Force.comp i (Force.addContext _ X)) (Force.addContext _ Y)
  have t := Row.MP.Witness.Reach.Pure.pairFunctional (d:=0) (x:=x) (i:=u)
    (y:=y) (j:=v) (z:=c) (w:=h) (A.map j)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
  have r := t.enlarge (show AddSeed.K ≤ K by decide) le_rfl
  have a := (r.inlineProof (extra X (extra Q (extra P ey)))).inlineProof
    (extra Q (extra P ex))
  exact pad ((a.inlineProof (extra P q)).inlineProof p) (by omega)

theorem zeroNode (A : Base Γ) (s : Pf Γ (numeralF x 0) 0) :
    Pf Γ (pairF x x x) 6200 := by
  have i := Force.addContext Γ (numeralF x 0)
  have j := Force.comp i (Force.addContext _ (number x))
  have h := Row.Rejection.Probe.literalNumber (x:=x) (j:=0) (A.map i).facts
    (by decide) (AddSeed.get List.mem_cons_self)
  have t := Tag.Scheme.zeroPair (x:=x) (A.map j)
    (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ List.mem_cons_self))
  exact (t.inlineProof (h.enlarge (show AddSeed.K ≤ K by decide) le_rfl)).inlineProof s

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
