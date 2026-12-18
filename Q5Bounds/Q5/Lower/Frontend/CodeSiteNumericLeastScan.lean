import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeast
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticScan

/-! # Choosing the actual numerical domain for the emission scan

The omega witness supplied by the site remains live while the scanner
chooses its table. A hit in the chosen set can subsequently be opened
at the very address read by the scanner.
-/
set_option pp.maxSteps 600
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {σ : Fin 4 → Fin n} {Q : HF.Formula n}

open private Line.omegaF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Strong.omegaPart from Q5Bounds.Q5.Lower.Frontend.CodeStrongAgreement
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Row.Rejection.Probe.Logic.Special.Alignment (Address)

structure Domain (Γ : List (HF.Formula n)) (U N : Fin n) : Prop extends Strong.Domain Γ N where
  live : Pf Γ (.mem N U) 0

theorem Domain.map (t : Domain Γ U N) (k : Force.extend f Γ Δ) :
    Domain Δ (f U) (f N) :=
  ⟨⟨carry k t.domain, carry k t.guards⟩, carry k t.live⟩

theorem Domain.mem (t : Domain Γ U N) (h : Pf Γ (number i) d) :
    Pf Γ (.mem i N) (max 26 d+1) := by
  have v : Pf Γ (Superhuge.both (.mem i N) (number i)) 2 :=
    (t.guards.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (v.right (of_decide_eq_true rfl)) h

private theorem pieces {A B C : HF.Formula n} (sm : depth (andF A (andF B C)) ≤ 120)
    (r : Pf Γ (andF A (andF B C)) 0) (t : Pf (C::B::A::Γ) Q d) :
    Pf Γ Q (d+120) := by
  have ka := Strong.fit (sm.trans (by decide))
  have kb : price (andF B C) ≤ K := Strong.fit (by rw [depth_and] at sm; omega)
  have b := (r.right ka).left kb
  have c := (r.right ka).right kb
  have u := ((t.inlineProof (extra B (extra A c))).inlineProof (extra A b)).inlineProof (r.left ka)
  exact pad u (by omega)

private theorem domainAt (h : Tag.Supplied Γ G s Λ) :
    Pf Γ (ex (Strong.omegaBody 0 (s 2).succ)) 192 := by
  have v := Strong.omegaPart h.ground.site.region
  rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at v
  exact v

theorem withDomain (h : Tag.Supplied Γ G s Λ) (sm : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ N, Domain Δ (f (s 2)) N → Pf Δ (rename f Q) d) : Pf Γ Q (d+500) := by
  let L := HF.Formula.mem 0 (s 2).succ
  let I := AddAdvance.induct (0 : Fin (n+1))
  let R := Strong.numbers (0 : Fin (n+1))
  let B := andF L (andF I R)
  let Θ := B :: Γ.map (rename Fin.succ)
  have sb : depth B ≤ 120 := of_decide_eq_true rfl
  have e := Force.comp (Strong.bind Γ B) (Force.comp (Force.addContext Θ L)
    (Force.comp (Force.addContext _ I) (Force.addContext _ R)))
  have t := go e 0 ⟨⟨get (.tail _ List.mem_cons_self), get List.mem_cons_self⟩,
    get (.tail _ (.tail _ List.mem_cons_self))⟩
  have u := pieces sb (get List.mem_cons_self) t
  exact pad ((domainAt h).exE (p:=B) (q:=Q) u (Strong.room (by rw [depth_ex];omega))
    (by unfold K price; omega)) (by omega)

theorem Fixed.hit {x y z : Fin n} (t : Fixed Γ O N U a b H) (w : Hit Γ H x y z)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i c r v, Address Δ 1 i (f x) (f y) (f z) c r v → Pf Δ (.mem i (f N)) 0 →
      Pf Δ (Strong.test O (four (f H) (f U) (f a) (f b)) i) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+102) := by
  obtain ⟨i,c,r,v,addr,mem⟩ := w
  let L := HF.Formula.mem i N
  let T := Strong.test O (four H U a b) i
  have e := Force.comp (Force.addContext Γ L) (Force.addContext _ T)
  have z := go e i c r v (addr.map e) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have k := t.out mem
  have u := (z.inlineProof (extra L k.2)).inlineProof k.1
  change Pf Γ (rename id Q) _ at u
  rw [renameId] at u
  exact pad u (by omega)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end

