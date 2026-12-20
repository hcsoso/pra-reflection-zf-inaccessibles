import TimeTravelZF.CertificateTransferCutoff

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Boot
open Program PRLogic PRA Scan Assembly Inaccessible
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command Launch.BankSeed.Numerals.Batch
variable {n : Nat} {Δ : List (Formula n)} {x y g : Term n}

def initialTape (k : Nat) (g : Term n) := (Mixed.now k (.zero 3) g .zero).tape

def policyIndependent (k : Nat) (pol : Program 3) (g : Term n) :
    Proof Δ (.eq (Mixed.now k pol g .zero).tape (initialTape k g)) := by
  have e := (Mixed.startEq (Δ := Δ) k pol g).eqTrans (Mixed.startEq k (.zero 3) g).symmEq
  exact mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode e)))

def initialLegal (k : Nat) (c a : Term n) :
    Proof Δ (.eq (.binary (game k).legal (History.header (Launch.root k c a)).budget
      (initialTape k (Launch.root k c a))) .one) :=
  Deduction.Permanent.legal (.conjLeft (.conjLeft (Mixed.beginSafe k (.zero 3) c a)))

def properFrom (k : Nat) (pol : Program 3) (g t : Term n)
    (h : Proof Δ (.eq (.binary Inaccessible.proper (Mixed.now k pol g .zero).tape t) .one)) :
    Proof Δ (.eq (.binary Inaccessible.proper (initialTape k g) t) .one) :=
  (mapTwo Inaccessible.proper (policyIndependent k pol g).symmEq (.refl t)).eqTrans h

def firstEdge (k : Nat) : Formula 3 :=
  .eq (.binary Inaccessible.proper (initialTape k (Launch.root k (.var 1) (.var 2))) (.var 0)) .one

def legal (k : Nat) : Formula 2 :=
  .eq (.binary (game k).legal (Root.headerPrice k)
    (initialTape k (Launch.root k (.var 0) (.var 1)))) .one

def edge (k : Nat) (w x : Term 2) :=
  Pattern.form (Pattern.extend (Root.pair k w x)) (firstEdge k)

def edgeOk {Γ : List (Formula 2)} (k : Nat) (w x : Term 2) :
    Proof Γ (well (.unary .succ w) (edge k w x)) :=
  Pattern.formProof (Root.pairOk k w x).up.valid (firstEdge k)

def legalRow {Γ : List (Formula 2)} (k : Nat) (w x : Term 2) (G : Ambient Γ w) :
    Row Γ w (G.tail 0) (Pattern.form (Root.pair k w x) (legal k)) :=
  Standard.applyFixed (Root.pairOk k w x) G (initialLegal k (.var 0) (.var 1))

end TimeTravelZF.Arithmetic.Certificate.Template.Boot
