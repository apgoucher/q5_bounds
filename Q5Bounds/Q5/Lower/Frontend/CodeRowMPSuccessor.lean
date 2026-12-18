import Q5Bounds.Q5.Lower.Frontend.CodeRowMPLaws

/-! # Arithmetic at the successor of the MP induction index -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Ring
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open DecoderArithmetic
open DecoderLookup (mpDist mpAssoc)
open private Line.rename_plus Line.rename_prod Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth Unpair.prodDepth
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Commutative (Facts)
open AddSeed (Pf Env ap get pad extra)
open Values (carry closedMap num succMap)
open Unpair (plusMap prodMap)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z u v i j p q w a b c : Fin n}

private theorem swapAdd (F : Facts Γ) (a : Pf Γ (plus x y z) d) :
    Pf Γ (plus y x z) (d+2^219) := by
  let r := plus x y z
  have h := commute (x:=x) (y:=y) (z:=z) (F.map (Force.addContext Γ r))
    (get List.mem_cons_self)
  exact h.inlineProof a

private theorem switchAdd {e t : Nat} (F : Facts Γ) (H : Unpair.Interchange.Ind Γ)
    (r : Pf Γ (plus a b x) d) (s : Pf Γ (plus a c y) e) (u : Pf Γ (plus x c z) t) :
    Pf Γ (plus y b z) (d+(e+(t+27119))) := by
  let l := plus a b x
  let m := plus a c y
  let n := plus x c z
  have k := Force.comp (Force.addContext Γ l) (Force.comp
    (Force.addContext (l :: Γ) m) (Force.addContext (m :: l :: Γ) n))
  have h := exchange (a:=a) (b:=b) (c:=c) (x:=x) (y:=y) (z:=z)
    (F.map k) (closedMap k H) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact ((h.inlineProof (extra m (extra l u))).inlineProof (extra l s)).inlineProof r

private theorem arrange (F : Facts Γ) (H : Unpair.Interchange.Ind Γ)
    (l : Pf Γ (plus a b c) 40) (s : Pf Γ (plus x y u) 0)
    (t : Pf Γ (plus a x p) 26048) (r : Pf Γ (plus b y q) 26048)
    (v : Pf Γ (plus c u w) 26048) (k : Pf Γ (plus c x z) 24) :
    Pf Γ (plus p q w) (2^221+160000) := by
  have a₁ := switchAdd F H s (swapAdd F k) (swapAdd F v)
  have a₂ := switchAdd F H l t k
  have a₃ := switchAdd F H (swapAdd F a₂) r a₁
  exact pad (swapAdd F a₃) (by decide)

theorem distNext (F : Facts Γ) (H : Unpair.Interchange.Ind Γ)
    (s : Pf Γ (successor i j) 24) (ni : Pf Γ (number i) 512)
    (old : Pf Γ (rename (fun _ => i) mpDist) 24)
    (sum : Pf Γ (plus x y u) 0) (l : Pf Γ (prodF x j p) 0)
    (r : Pf Γ (prodF y j q) 0) (t : Pf Γ (prodF u j w) 0) :
    Pf Γ (plus p q w) (2^222) := by
  refine pad (Values.pick (p:=plus p q w) (e:=2^221+160144) Values.mulSize
    (F.data.mulAt (input l) ni) (by rw [Unpair.plusDepth]; decide) ?_) (by decide)
  intro m Δ f k a _ la
  rw [Line.rename_plus]
  refine Values.pick (p:=plus (f p) (f q) (f w)) (e:=2^221+160096) Values.mulSize
    ((F.map k).data.mulAt (num k (input r)) (num k ni)) (by rw [Unpair.plusDepth]; decide) ?_
  intro o Θ g h b _ rb
  rw [Line.rename_plus]
  have e := Force.comp k h
  refine Values.pick (p:=plus (g (f p)) (g (f q)) (g (f w))) (e:=2^221+160048)
    Values.mulSize ((F.map e).data.mulAt (num e (input t)) (num e ni))
    (by rw [Unpair.plusDepth]; decide) ?_
  intro v Λ u' j' c nc tc
  rw [Line.rename_plus]
  have m₁ := Force.comp e j'
  have B := F.map m₁
  have l₁ : Pf Λ (prodF (u' (g (f x))) (u' (g (f i))) (u' (g a))) 24 :=
    Values.relMap j' (Values.relMap h la)
  have r₁ : Pf Λ (prodF (u' (g (f y))) (u' (g (f i))) (u' b)) 24 := Values.relMap j' rb
  have t₁ : Pf Λ (prodF (u' (g (f u))) (u' (g (f i))) c) 24 := tc
  have d₁ := carry m₁ old
  rw [Line.rename_comp] at d₁
  have z := distApply d₁ (pad (plusMap j' (plusMap h (plusMap k sum))) (by decide : 0 ≤ 24)) l₁ r₁ t₁
  have v₁ := previous B (succMap m₁ s) l₁ (prodMap j' (prodMap h (prodMap k l)))
  have v₂ := previous B (succMap m₁ s) r₁ (prodMap j' (prodMap h (prodMap k r)))
  have v₃ := previous B (succMap m₁ s) t₁ (prodMap j' (prodMap h (prodMap k t)))
  refine Values.pick (p:=plus (u' (g (f p))) (u' (g (f q))) (u' (g (f w))))
    (e:=2^221+160000) Values.addSize (B.data.sum (pad nc (by decide)) (num m₁ (input l)))
    (by rw [Unpair.plusDepth]; decide) ?_
  intro n' Ψ f' a' w' _ last
  rw [Line.rename_plus]
  exact arrange (z:=w') (B.map a') (closedMap (Force.comp m₁ a') H) (plusMap a' z)
    (plusMap a' (plusMap m₁ sum)) (plusMap a' v₁) (plusMap a' v₂) (plusMap a' v₃) last

private theorem finishAssoc (F : Facts Γ)
    (guard : Pf Γ (rename (fun _ => x) mpDist) 0)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (na : Pf Γ (number a) 512) (np : Pf Γ (number p) 512)
    (u₁ : Pf Γ (prodF x a b) 38) (u₂ : Pf Γ (prodF x y u) 0)
    (u₃ : Pf Γ (prodF x p z) 24) (s : Pf Γ (plus a y p) 26048)
    (t : Pf Γ (plus b u w) 26048) : Pf Γ (prodF x p w) (2^220+52052) := by
  have l := Commutative.mul F.data F.compare F.left F.addInd F.ind nx na (pad u₁ (by decide))
  have r := Commutative.mul F.data F.compare F.left F.addInd F.ind nx ny (pad u₂ (by decide))
  have m := Commutative.mul F.data F.compare F.left F.addInd F.ind nx np (pad u₃ (by decide))
  have v := distApply (pad guard (by decide)) (pad s (by decide : 26048 ≤ 2^220)) l r m
  let h := plus b u z
  let k := plus b u w
  have B := (F.map (Force.addContext Γ h)).map (Force.addContext (h :: Γ) k)
  have e := Unpair.LeftProof.sameAdd (x:=b) (y:=u) (u:=z) (v:=w) B.data B.compare
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have c := Unpair.LeftProof.moveProduct B.data.basis.env e (extra k (extra h (pad u₃ (by decide))))
  exact (c.inlineProof (extra h t)).inlineProof v

theorem assocNext (F : Facts Γ)
    (s : Pf Γ (successor i j) 24) (ni : Pf Γ (number i) 512)
    (old : Pf Γ (rename (fun _ => i) mpAssoc) 24)
    (guard : Pf Γ (rename (fun _ => x) mpDist) 0)
    (l : Pf Γ (prodF x y u) 0) (r : Pf Γ (prodF y j p) 0) (t : Pf Γ (prodF u j w) 0) :
    Pf Γ (prodF x p w) (2^222) := by
  refine pad (Values.pick (p:=prodF x p w) (e:=2^220+52148) Values.mulSize
    (F.data.mulAt (input r) ni) (by rw [Unpair.prodDepth]; decide) ?_) (by decide)
  intro m Δ f k a na ra
  rw [Line.rename_prod]
  refine Values.pick (p:=prodF (f x) (f p) (f w)) (e:=2^220+52100) Values.mulSize
    ((F.map k).data.mulAt (num k (input t)) (num k ni)) (by rw [Unpair.prodDepth]; decide) ?_
  intro o Θ g h b _ tb
  rw [Line.rename_prod]
  have e := Force.comp k h
  have B := F.map e
  have r₁ : Pf Θ (prodF (g (f y)) (g (f i)) (g a)) 24 := Values.relMap h ra
  have t₁ : Pf Θ (prodF (g (f u)) (g (f i)) b) 24 := tb
  have d₁ := carry e old
  have d₂ := carry e guard
  rw [Line.rename_comp] at d₁ d₂
  have row := assocApply d₁ d₂ (prodMap h (prodMap k l)) r₁ t₁
  have v₁ := previous B (succMap e s) r₁ (prodMap h (prodMap k r))
  have v₂ := previous B (succMap e s) t₁ (prodMap h (prodMap k t))
  have np := Commutative.mulNumber (pad r (by decide))
  refine Values.pick (p:=prodF (g (f x)) (g (f p)) (g (f w))) (e:=2^220+52052)
    Values.mulSize (B.data.mulAt (num e (input l)) (num e np)) (by rw [Unpair.prodDepth]; decide) ?_
  intro n' Ψ f' a' z _ last
  rw [Line.rename_prod]
  have m₁ := Force.comp e a'
  have d₃ := carry m₁ guard
  rw [Line.rename_comp] at d₃
  exact finishAssoc (z:=z) (F.map m₁) d₃ (num a' (num h (num k (input l)))) (num a' (num h (num k (input r))))
    (pad (num a' (num h na)) (by decide)) (num a' (num h (num k np))) (prodMap a' row) (prodMap a' (prodMap h (prodMap k l))) last
    (plusMap a' v₁) (plusMap a' v₂)

theorem advance (F : Facts Γ) (H : Unpair.Interchange.Ind Γ)
    (s : Pf Γ (successor i j) 24) (ni : Pf Γ (number i) 512)
    (h : Pf Γ (ringAt i) 0) : Rows Γ j AddSeed.K (2^222) := by
  have b : price (ringAt i) ≤ AddSeed.K := by rw [price,ringDepth]; decide
  constructor
  · intro m Δ f k x y u p q w a v r z
    have old := carry k (h.right b)
    rw [Line.rename_comp] at old
    exact distNext (F.map k) (closedMap k H) (succMap k s) (num k ni) old a v r z
  · intro m Δ f k x y u p w g l r t
    have old := carry k (h.left b)
    rw [Line.rename_comp] at old
    exact assocNext (F.map k) (succMap k s) (num k ni) old g l r t

theorem successorLaw : Next := by
  intro n Γ U i j A s ni _ h
  have H : Unpair.Interchange.Ind Γ := A.laws (Values.sep (Unpair.Interchange.point 1 0))
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  let l := successor i j
  let r := number i
  let b := ringAt i
  have k := Force.comp (Force.addContext Γ l) (Force.comp
    (Force.addContext (l :: Γ) r) (Force.addContext (r :: l :: Γ) b))
  have m := advance (i:=i) (j:=j) (A.facts.map k) (closedMap k H)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have v := (m.close (by decide)).enlarge (show AddSeed.K ≤ Strong.K from by decide) le_rfl
  exact Strong.pad (((v.inlineProof (Strong.extra r (Strong.extra l h))).inlineProof
    (Strong.extra l ni)).inlineProof s) (by decide)

theorem arithmeticProof : Arithmetic := arithmetic successorLaw

end Q5Bounds.Frontend.SetProof.Row.MP.Ring
end
