import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductBase
import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementOriginal

/-! # Closing the temporary lookup table under its three binders

The region supplies the ordered pairs. Separation forms a single
table before the live stack, the numerical index and the result
are chosen. The two local directions need only the current triple.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth)
open Strong (Pf pad ap get extra fit K)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (lookupTest iffF)
open GuardRewrite.Lookup (raw atValue atStack tripleDepth rawDepth pointDepth lawDepth stackDepth)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {U L s i x : Fin n}
    {σ : Fin 4 → Fin n} {p : HF.Formula n}

structure LookupRules : Prop where
  read : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U L i s x : Fin n} {σ : Fin 4 → Fin n},
    Ground Γ U → Pf Γ (Strong.law lookupTest U L σ) 0 →
    Pf Γ (tripleF L i s x) 0 → Pf Γ (raw s i x) 30000
  write : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U L i s x : Fin n} {σ : Fin 4 → Fin n},
    Ground Γ U → Pf Γ (Strong.law lookupTest U L σ) 0 →
    Pf Γ (number i) 512 → Pf Γ (.mem s U) 128 → Pf Γ (.mem x U) 128 →
    Pf Γ (raw s i x) 0 → Pf Γ (tripleF L i s x) 30000

private theorem mapped {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (inc : Force.extend f Γ Δ) (a : Pf Γ (Strong.law lookupTest U L σ) 0) :
    Pf Δ (Strong.law lookupTest (f U) (f L) (f ∘ σ)) 0 := by
  have b := Strong.carry inc a
  rw [Strong.renameLaw] at b
  exact b

private theorem tablePoint (r : LookupRules) (G : Ground Γ U)
    (a : Pf Γ (Strong.law lookupTest U L σ) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128)
    (hx : Pf Γ (.mem x U) 128) : Pf Γ (iffF (tripleF L i s x) (raw s i x)) 30026 := by
  let H := tripleF L i s x
  let R := raw s i x
  have e := Force.addContext Γ H
  have g := Force.addContext Γ R
  have b : Pf (H :: Γ) R 30000 :=
    r.read (G.map e) (mapped e a) (get List.mem_cons_self)
  have c : Pf (R :: Γ) H 30000 :=
    r.write (G.map g) (mapped g a) (extra R ni) (extra R hs) (extra R hx)
      (get List.mem_cons_self)
  have l : Pf Γ (H.imp R) 30002 := b.impI.enlarge (max_le le_rfl (fit (by rw [depth,show depth H = 30 from tripleDepth ..,show depth R = 188 from rawDepth ..];decide))) le_rfl
  have u : Pf Γ (R.imp H) 30002 := c.impI.enlarge (max_le le_rfl (fit (by rw [depth,show depth H = 30 from tripleDepth ..,show depth R = 188 from rawDepth ..];decide))) le_rfl
  exact l.andI u (fit ((pointDepth L s i x).le.trans (by decide)))

private theorem tableIndex (r : LookupRules) (G : Ground Γ U)
    (a : Pf Γ (Strong.law lookupTest U L σ) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128) :
    Pf Γ (GuardRewrite.Lookup.law L U s i) 30032 := by
  let j := Strong.bind Γ (.mem 0 U.succ)
  have u := tablePoint (i:=i.succ) (x:=0) (s:=s.succ)
    r (G.map j) (mapped j a) (Strong.carry j ni) (Strong.carry j hs) (get List.mem_cons_self)
  exact u.impI.allI.enlarge (max_le (max_le le_rfl (fit (by rw [depth,depth,pointDepth];decide))) (fit (by rw [depth,depth,depth,pointDepth];decide))) le_rfl

private theorem tableStack (r : LookupRules) (G : Ground Γ U)
    (a : Pf Γ (Strong.law lookupTest U L σ) 0)
    (hs : Pf Γ (.mem s U) 128) : Pf Γ (atStack L U s) 30038 := by
  let j := Strong.bind Γ (number 0)
  have u := tableIndex (i:=0) (s:=s.succ) r (G.map j) (mapped j a)
    (get List.mem_cons_self) (Strong.carry j hs)
  exact u.impI.allI.enlarge (max_le (max_le le_rfl (fit (by rw [depth,DecoderLookup.numberDepth,lawDepth];decide))) (fit (by rw [depth,depth,DecoderLookup.numberDepth,lawDepth];decide))) le_rfl

private theorem tableClosed (r : LookupRules) (G : Ground Γ U)
    (a : Pf Γ (Strong.law lookupTest U L σ) 0) : Pf Γ (GuardRewrite.Lookup.table L U) 30044 := by
  let j := Strong.bind Γ (.mem 0 U.succ)
  have u := tableStack (s:=0) r (G.map j) (mapped j a) (get List.mem_cons_self)
  exact u.impI.allI.enlarge (max_le (max_le le_rfl (fit (by rw [depth,depth,stackDepth];decide))) (fit (by rw [depth,depth,depth,stackDepth];decide))) le_rfl

theorem withLookup (r : LookupRules) (G : Ground Γ U) (sm : depth p ≤ 2000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ L, Pf Δ (GuardRewrite.Lookup.table L (f U)) 512 → Pf Δ (rename f p) d) :
    Pf Γ p (d+2^227) := by
  obtain ⟨_,e⟩ := G.site.testInputs
  have h : depth lookupTest ≤ 1000 := DecoderLookup.lookupTestDepth.le.trans (by decide)
  have s := Strong.separate (Strong.paid e (P:=lookupTest)
    (.tail _ List.mem_cons_self)) h U (fun _ => U)
  let W := Strong.law lookupTest U.succ (0 : Fin (n+1)) (fun _ => U.succ)
  have b := Strong.bind Γ W
  have g := tableClosed (σ:=fun _ => U.succ) (L:=0) r (G.map b) (get List.mem_cons_self)
  let Q := GuardRewrite.Lookup.table (0 : Fin (n+1)) U.succ
  have v := body (Force.comp b (Force.addContext (W :: Γ.map (rename Fin.succ)) Q))
    0 (get List.mem_cons_self)
  exact pad (s.exE (q:=p) (v.inlineProof g)
    (Strong.room ((Strong.subsetSize h ..).trans (by decide)))
    (Strong.room (sm.trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
