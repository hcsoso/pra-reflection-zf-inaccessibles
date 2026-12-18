import TimeTravelZF.BoundarySupplyRun
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

def start (k : Nat) (next : Program 3) : Program 3 :=
  Program.ifZero.apply₃ (.proj 0)
    (pairCode.apply₂ (.zero 3) (compile k (SourceBudget.leading next))) next

def initial (k : Nat) (next : Program 3) (g : Term n) :
    Proof Δ (.eq (reg k (start k next) g .zero) (regs k (SourceBudget.leading next) g .zero)) :=
  (startEq _ _ _).eqTrans (zeroEq _ _ _).symmEq

def first (k : Nat) (next : Program 3) (g : Term n) :
    Proof Δ (.eq (action k (start k next) g .zero)
      (ordinary (choiceAt k (compile k (SourceBudget.leading next)) g .zero))) := by
  let v := reg k (start k next) g .zero
  let ys := triple .zero v g
  have e := mapThree (compile k (SourceBudget.leading next)) (.refl .zero)
    (initial (Δ := Δ) k next g) (.refl g)
  exact takeZero (.proj 0) _ _ ys (.equation (.proj 0 ys))
    (binaryComp .pairCode (.zero 3) _ ys (.equation (.zero ys)) e)

def afterFirst (k : Nat) (next : Program 3) (g : Term n) :
    Proof Δ (.eq (reg k (start k next) g .one) (regs k (SourceBudget.leading next) g .one)) :=
  (succEq k _ g .zero).eqTrans ((normalEq (initial k next g) (first k next g)
    k (fst g)).eqTrans (nextEq k _ g .zero).symmEq)

def readyFirst (k : Nat) (next : Program 3) (p : Term n) :
    Proof Δ (enabled k (start k next) (SourceBudget.input k p) .zero) :=
  normalOK (initial k next _) (first k next _) (.conjLeft (SourceBudget.step k next p))

def continuation (k : Nat) (next : Program 3) (g i : Term n) :
    let pol := start k next
    let j := Term.unary .succ i
    Proof Δ (.eq (action k pol g j) (.ternary next j (reg k pol g j) g)) := by
  let ys := triple (.unary .succ i) (reg k (start k next) g (.unary .succ i)) g
  exact takeSucc (.proj 0) _ _ ys (.equation (.proj 0 ys)) (.refl _)

def tokenShape (k : Nat) : Term n := Travel.Multi.row (.numeral k) (.numeral (k+1)) (.numeral (k+2))
def reserveTail (k : Nat) (N : Term n) :=
  pair .one (pair (.unary .succ N) (indices (.numeral (k+1))))

def tokenBase (eq : Proof Δ (.eq z (tokenShape k))) :
    Proof Δ (.eq (Bank.base z) (.numeral k)) :=
  (Ledger.headEqOf ((Ledger.tailEqOf eq).eqTrans (Script.Scan.tailEq _ _))).eqTrans (headEq _ _)

def tokenOwner (eq : Proof Δ (.eq z (tokenShape k))) :
    Proof Δ (.eq (Bank.owner z) (.numeral (k+2))) := by
  have a := (Ledger.tailEqOf eq).eqTrans (Script.Scan.tailEq _ _)
  have b := (Ledger.tailEqOf a).eqTrans (Script.Scan.tailEq _ _)
  have c := (Ledger.tailEqOf b).eqTrans (Script.Scan.tailEq _ _)
  exact (Ledger.headEqOf c).eqTrans (headEq _ _)

def atCut (next : Program 3) (p : Term n)
    (token : Proof Δ (.eq z (tokenShape k)))
    (binding : Proof Δ (Travel.slot (Env.obj w) a (.numeral (k+2)))) :
    let g := SourceBudget.input k p
    let N := amount (.unary (SourceBudget.fuel k) p)
    Proof Δ (pre k (now k (start k next) g .one) (pad labels 5) w a z
      (.numeral (k+1)) (reserveTail k N) .zero two (.unary .succ N)
      (indices (.numeral (k+2))) (before k N)) := by
  let g := SourceBudget.input k p
  let N := amount (.unary (SourceBudget.fuel k) p)
  have eq := afterFirst (Δ := Δ) k next g
  have board := mapOne .rightCode (mapOne .leftCode (mapOne .leftCode eq))
  have log := mapOne .leftCode (mapOne .leftCode (mapOne .leftCode eq))
  have facts := (liveFacts k next p).change board
  have paid := facts.debit
  have al := BankSeed.rewrite log (alignLive k next p)
  have pg := (mapTwo Lists.lookup log (.refl _)).eqTrans (Prefix.pageLive k next p)
  have fuel := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode board)))
  have hx := replaceBound (.refl _) (mapOne .succ (tokenBase token).symmEq) facts.hx
  have roof : Proof Δ (ceiling k (debit (now k (start k next) g .one).board)
      (.numeral k) (.numeral (k+1)) (reserveTail k N)) :=
    .conjIntro paid.hw (.conjIntro paid.roof paid.first)
  have edge : Proof Δ (Prefix.link k (now k (start k next) g .one).log
      (debit (now k (start k next) g .one).board) (pad labels 5) (.numeral (k+1))
      (.numeral (k+2)) (iDot k N) two Ledger.bank (before k N)) :=
    .conjIntro paid.hw (.conjIntro paid.hi (.conjIntro paid.last
      (.conjIntro paid.insert (.conjIntro (.conjRight al) pg))))
  exact .conjIntro (.conjIntro (liveEq fuel.symmEq (liveFuel k next p)) hx)
    (.conjIntro al (.conjIntro
      (replaceBound (.refl _) (mapOne .succ (tokenOwner token).symmEq) paid.hi)
      (.conjIntro (Numerals.move (.refl _) (tokenBase token) roof)
        (Prefix.transport (.refl _) (.refl _) (.refl _) (Inputs.value binding) edge))))

end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
