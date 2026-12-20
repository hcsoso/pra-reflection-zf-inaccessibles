import TimeTravelZF.CertificatePolicyFromOrdinary

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.JournalCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open PathCode (binary)
open ScannerCode (fixedP)
open Parameter (composition recOk)
variable {n m : Nat} {Δ : List (Formula n)} {w x y z g : Term n}

def twoOk {a b f : Term n} (hf : Proof Δ (symbolOk (.numeral 2) f))
    (ha : Proof Δ (symbolOk w a)) (hb : Proof Δ (symbolOk w b)) :
    Proof Δ (symbolOk w (binary f a b)) :=
  composition hf (Fuel.consVector ha (Fuel.consVector hb (Fuel.nilVector _)))

def chooseOk {a b c : Term n} (ha : Proof Δ (symbolOk w a)) (hb : Proof Δ (symbolOk w b))
    (hc : Proof Δ (symbolOk w c)) :
    Proof Δ (symbolOk w (GateCode.threeArgs (.numeral (program .ifZero)) a b c)) :=
  composition (fixedSymbol .ifZero)
    (Fuel.consVector ha (Fuel.consVector hb (Fuel.consVector hc (Fuel.nilVector _))))

def lessOk {a b c d : Term n} (ha : Proof Δ (symbolOk w a)) (hb : Proof Δ (symbolOk w b))
    (hc : Proof Δ (symbolOk w c)) (hd : Proof Δ (symbolOk w d)) :
    Proof Δ (symbolOk w (GateCode.less a b c d)) :=
  chooseOk (twoOk (fixedSymbol .sub) hb ha) hd hc

def selectOk (j : Nat) (a : Proof Δ (symbolOk (.numeral j) x))
    (b : Proof Δ (symbolOk (.numeral j) y)) (c : Proof Δ (symbolOk (.numeral j) z)) :
    Proof Δ (symbolOk (.numeral j) (GateCode.select j x y z)) :=
  lessOk a (fixedSymbol (constNat j 1)) c (lessOk a (fixedSymbol (constNat j 2)) b c)

def entryOk (h : Proof Δ (symbolOk (.numeral 2) x)) :
    Proof Δ (symbolOk (.numeral 2) (entry x)) :=
  twoOk h (fixedSymbol (getDefault.apply₂ (Program.leftCode.apply₁ (.proj (n := 2) 1)) (.proj 0)))
    (fixedSymbol (Program.rightCode.apply₁ (.proj (n := 2) 1)))

def advanceOk (h : Proof Δ (symbolOk (.numeral 2) x)) :
    Proof Δ (symbolOk (.numeral 3) (advance x)) :=
  selectOk 3 (twoOk h (fixedSymbol (.proj (n := 3) 0)) (fixedSymbol (.proj (n := 3) 2)))
    (fixedSymbol (.proj (n := 3) 1)) (fixedSymbol (Program.succ.apply₁ (.proj (n := 3) 0)))

def verifyOk (h : Proof Δ (symbolOk (.numeral 2) x)) :
    Proof Δ (symbolOk (.numeral 2) (verify x)) :=
  recOk (fixedSymbol (.zero 1)) (advanceOk (entryOk h))

def compareOk {σ : Pattern.Slots n m} (v : Pattern.Valid Δ w σ)
    (h : Proof Δ (symbolOk (.numeral 2) x)) (l t : Term m) :
    Proof Δ (well w (compare σ x l t)) :=
  equalsOk (applicationOk h (Pattern.argsProof
    (fun i : Fin 2 => Pattern.expr (σ 0) (Fin.cases (motive := fun _ => Term m) l (fun j => Fin.cases (motive := fun _ => Term m) t Fin.elim0 j) i))
    (fun _ => Pattern.exprProof _ (v 0) _))) (Pattern.exprProof _ (v 0) .zero)

end TimeTravelZF.Arithmetic.Certificate.JournalCode
