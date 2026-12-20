import TimeTravelZF.CertificateRecoverPrice

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Root
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (expr extend)
variable {Δ : List (Formula 2)} {w x a c : Term 2}

def rawOk (k : Nat) (w x : Term 2) (d : Nat) (f : Program 2) :
    Proof Δ (well (.unary .succ (Pattern.width w d)) (rawLegal k w x d f)) := by
  have v := laterOk (Δ := Δ) k w x d
  exact (Standard.scope Δ).syntaxOk (e := extend (later k w x d))
    ⟨Pattern.extendOk v.valid,v.stable.push⟩
    (.eq (.binary f (priceAt k (.var 1) (.var 2)) (.var 0)) .one)

def convert (k : Nat) (w x : Term 2) (d : Nat) (L : HistoryInduction.Language)
    (G : Ambient Δ (Pattern.width w d)) (hc : Proof Δ (well (.unary .succ (Pattern.width w d)) c))
    (ha : Proof Δ (well (.unary .succ (Pattern.width w d)) a))
    (major : Row Δ (Pattern.width w d) (G.tail 0)
      (Maximal.existsCode (conj c (conj (rawLegal k w x d L.legal) a)))) :
    Row Δ (Pattern.width w d) (G.tail 0)
      (Maximal.existsCode (conj c (conj (Maximal.admissible L
        (Layout.amount k (RootCode.root w x d))) a))) := by
  have u := rawOk (Δ := Δ) k w x d L.legal
  have v := Maximal.admissibleOk (Δ := Δ) L (Layout.amountOk k (RootCode.rootOk w x d))
  have h := andOk hc (andOk u ha)
  let B := G.up.push h
  have ctx := B.valid 0
  have data := premise (G.valid 1) h
  have left := leftRow ctx hc data
  have right := rightRow ctx (andOk u ha) data
  have legal := applyRow ctx v (reprice k w x d L B).check (leftRow ctx u right)
  have row := pairRow ctx hc (andOk v ha) left (pairRow ctx v ha legal (rightRow ctx ha right))
  let r : Row Δ (.unary .succ (Pattern.width w d)) (B.tail 0)
      (conj c (conj (Maximal.admissible L (Layout.amount k (RootCode.root w x d))) a)) := ⟨_,row⟩
  exact mapExists G h (andOk hc (andOk v ha)) major
    (r.context (mapTwo .nodeCode (.refl _) (G.shift 0).symmEq))

end TimeTravelZF.Arithmetic.Certificate.Template.Root
