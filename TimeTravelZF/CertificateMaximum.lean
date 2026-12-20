import TimeTravelZF.CertificateHistoryRow

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Maximal
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly HistoryInduction
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

variable {g p q : Term n}

variable (L : Language)

def existsCode (a : Term n) := cons (.numeral 5) a
def memberAt (b a : Term n) := Term.binary (TI.memberP L) b a
def start (b a : Term n) := existsCode (memberAt L b a)
def finalRow (b a : Term n) := conj (memberAt L b a) (Assembly.neg (.binary (TI.moreP L) b a))
def maximal (b a : Term n) := existsCode (finalRow L b a)

def binary (j : Nat) (l : Proof Δ (.eq (.app f (slots b a)) x))
    (r : Proof Δ (.eq (.app k (slots b a)) y)) :
    Proof Δ (.eq (.app (TI.bin j f k) (slots b a)) (cons (.numeral j) (cons x y))) :=
  wrapAt j (pairAt l r)

def buildEq (b a : Term n) :
    Proof Δ (.eq (.binary (TI.build L) b a) (arrow (start L b a) (maximal L b a))) := by
  let xs := slots b a
  have h : Proof Δ (.eq (.app (TI.memberP L) xs) (memberAt L b a)) := .refl _
  have r : Proof Δ (.eq (.app (TI.moreP L) xs) (.binary (TI.moreP L) b a)) := .refl _
  have z := (constantAt (Δ := Δ) (Coding.node 0 0) xs).eqTrans (nodeNumeral 0 0)
  exact binary 3 (wrapAt 5 h) (wrapAt 5 (binary 2 h (binary 3 r z)))

def maximumCode (w g b a p : Term n) :=
  MP.code (start L b a) (tiCode L w g b a) p

def maximum (ctx : Proof Δ (envOk w g)) (budget : Proof Δ (expression w b))
    (property : Proof Δ (well (.unary .succ w) a))
    (seed : Proof Δ ((rules L).ok p w g (start L b a))) :
    Proof Δ ((rules L).ok (maximumCode L w g b a p) w g (maximal L b a)) := by
  have e := mapTwo .nodeCode (Proof.refl (Δ := Δ) w)
    (mapTwo .nodeCode (.refl g) (buildEq L b a))
  exact MP.execute (rules L).last ((ti L ctx budget property).eqTrans e) seed

def refuteCode (w g b a p q : Term n) :=
  MP.code (maximal L b a) q (maximumCode L w g b a p)

def refute (ctx : Proof Δ (envOk w g)) (budget : Proof Δ (expression w b))
    (property : Proof Δ (well (.unary .succ w) a))
    (seed : Proof Δ ((rules L).ok p w g (start L b a)))
    (escape : Proof Δ ((rules L).ok q w g (Assembly.neg (maximal L b a)))) :
    Proof Δ ((rules L).ok (refuteCode L w g b a p q) w g bottom) :=
  MP.execute (rules L).last escape (maximum L ctx budget property seed)

end TimeTravelZF.Arithmetic.Certificate.Maximal