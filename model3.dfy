module Model3 {

    datatype EventType = TriggerSleep | Sleep | Wakeup | Timeout

    // class Event {
    //     var evType: EventType
    //     var time: nat
    //     var location: nat
    //     constructor (initEvType: EventType, initTime: nat, initLocation: nat) {
    //         evType := initEvType;
    //         time := initTime;
    //         location := initLocation;
    //     }
    // }
    
    datatype Event = Event(evType: EventType, time: nat, location: nat)
    
    datatype State = State(time: nat, workers: seq<nat>, workersCMView: seq<nat>, numActive: nat, pendingTS: array<Event>, pendingS: array<Event>, pendingW: array<Event>, pendingT: array<Event>, cursorTS: int, cursorS: int, cursorW: int, cursorT: int)

    /**** Spec predicates ****/
    
    predicate Next(s: State, s': State, timeoutCM: nat, tSleep: nat, tWakeup: nat) {
        // TODO: Fill this in!
        true
    }
    
    /**** Useful predicates ****/

    predicate StateTypeChecks(s: State)
    reads s.pendingTS//, set ev | ev in s.pendingTS[..]
    reads s.pendingS//, set ev | ev in s.pendingS[..]
    reads s.pendingW//, set ev | ev in s.pendingW[..]
    reads s.pendingT//, set ev | ev in s.pendingT[..]
    {
        && WorkersTypeCheck(s.workers)
        && WorkersTypeCheck(s.workersCMView)
        // && pendingEventsTypeCheck(s)
    }

    predicate WorkersTypeCheck(workers: seq<nat>) {
        forall i :: 0 <= i < |workers| ==> workers[i] in {0, 1}
    }

    predicate pendingEventsTypeCheck(s: State)
    reads s.pendingTS//, set ev | ev in s.pendingTS[..]
    reads s.pendingS//, set ev | ev in s.pendingS[..]
    reads s.pendingW//, set ev | ev in s.pendingW[..]
    reads s.pendingT//, set ev | ev in s.pendingT[..]
    {
        && PendingTriggerSleepsTypeCheck(s.pendingTS, |s.workers|)
        && PendingSleepsTypeCheck(s.pendingS, |s.workers|)
        && PendingWakeupsTypeCheck(s.pendingW, |s.workers|)
        && PendingTimeoutsTypeCheck(s.pendingT, |s.workers|)
    }
    
    predicate PendingTriggerSleepsTypeCheck(arr: array<Event>, len: nat)
    reads arr//, set ev | ev in arr[..]
    {
        && forall i :: 0 <= i <= arr.Length - 1 ==> arr[i].location <= len - 1
        && forall i :: 0 <= i <= arr.Length - 1 ==> arr[i].evType == TriggerSleep
    }

    predicate PendingSleepsTypeCheck(arr: array<Event>, len: nat)
    reads arr//, set ev | ev in arr[..]
    {
        && forall i :: 0 <= i <= arr.Length - 1 ==> arr[i].location <= len - 1
        && forall i :: 0 <= i <= arr.Length - 1 ==> arr[i].evType == Sleep
    }

    predicate PendingWakeupsTypeCheck(arr: array<Event>, len: nat)
    reads arr//, set ev | ev in arr[..]
    {
        && forall i :: 0 <= i <= arr.Length - 1 ==> arr[i].location <= len - 1
        && forall i :: 0 <= i <= arr.Length - 1 ==> arr[i].evType == Wakeup
    }

    predicate PendingTimeoutsTypeCheck(arr: array<Event>, len: nat)
    reads arr//, set ev | ev in arr[..]
    {
        && forall i :: 0 <= i <= arr.Length - 1 ==> arr[i].location <= len - 1
        && forall i :: 0 <= i <= arr.Length - 1 ==> arr[i].evType == Timeout
    }
    
    predicate IsValidInitialConfig(initState: State, minWorkers: nat, timeoutCM: nat, tSleep: nat, tWakeup: nat)
    reads initState.pendingTS//, set ev | ev in initState.pendingTS[..]
    reads initState.pendingS//, set ev | ev in initState.pendingS[..]
    reads initState.pendingW//, set ev | ev in initState.pendingW[..]
    reads initState.pendingT//, set ev | ev in initState.pendingT[..]
    requires forall i :: 0 <= i < |initState.workers| ==> initState.workers[i] in {0, 1}
    requires forall i :: 0 <= i < |initState.workersCMView| ==> initState.workersCMView[i] in {0, 1}
    {
        && 0 < minWorkers
        && 0 < |initState.workers|
        && 0 < |initState.workersCMView|
        && |initState.workers| == |initState.workersCMView|
        && initState.numActive == getNumActive(initState.workers)
        && minWorkers < |initState.workers|
        && getNumActive(initState.workersCMView) == minWorkers
        && timeoutCM > 0 && tSleep > 0 && tWakeup > 0
        && EventsAreSorted(initState.pendingTS)
        && EventsAreSorted(initState.pendingS)
        && EventsAreSorted(initState.pendingW)
        && EventsAreSorted(initState.pendingT)
        && TriggerSleepsAreBounded(initState)
        && WakeupsAreBounded(initState, tWakeup)
        && TimeoutsAreBounded(initState, timeoutCM)
        && NoSleeps(initState)
        && TriggerSleepsTypeCheck(initState)
        && SleepsTypeCheck(initState)
        && WakeupsTypeCheck(initState)
        && TimeoutsTypeCheck(initState)
        && EnoughTimeoutsAndWakeups(initState)
        && ExistsIdleWorker(initState, minWorkers)
    }

    predicate EventsAreSorted(evArr: array<Event>)
    reads evArr//, set ev | ev in evArr[..]
    {
        forall i :: 0 <= i < evArr.Length - 1 ==> evArr[i].time <= evArr[i + 1].time
    }

    predicate TriggerSleepsAreBounded(s: State)
    reads s.pendingTS//, set ev | ev in s.pendingTS[..]
    {
        forall i :: 0 <= i <= s.pendingTS.Length - 1 ==> s.time <= s.pendingTS[i].time
    }
    
    predicate WakeupsAreBounded(s: State, tWakeup: nat)
    reads s.pendingW//, set ev | ev in s.pendingW[..]
    {
        forall i :: 0 <= i <= s.pendingW.Length - 1 ==> s.time <= s.pendingW[i].time <= s.time + tWakeup
    }

    predicate TimeoutsAreBounded(s: State, timeoutCM: nat)
    reads s.pendingT//, set ev | ev in s.pendingT[..]
    {
        forall i :: 0 <= i <= s.pendingT.Length - 1 ==> s.time <= s.pendingT[i].time <= s.time + timeoutCM
    }
    
    predicate NoSleeps(s: State) {
        s.pendingS.Length == 0
    }

    predicate TriggerSleepsTypeCheck(s: State)
    reads s.pendingTS//, set ev | ev in s.pendingTS[..]
    {
        forall i :: 0 <= i <= s.pendingTS.Length - 1 ==> s.pendingTS[i].evType == TriggerSleep
    }

    predicate SleepsTypeCheck(s: State)
    reads s.pendingS//, set ev | ev in s.pendingS[..]
    {
        forall i :: 0 <= i <= s.pendingS.Length - 1 ==> s.pendingS[i].evType == Sleep
    }

    predicate WakeupsTypeCheck(s: State)
    reads s.pendingW//, set ev | ev in s.pendingW[..]
    {
        forall i :: 0 <= i <= s.pendingW.Length - 1 ==> s.pendingW[i].evType == Wakeup
    }

    predicate TimeoutsTypeCheck(s: State)
    reads s.pendingT//, set ev | ev in s.pendingT[..]
    {
        forall i :: 0 <= i <= s.pendingT.Length - 1 ==> s.pendingT[i].evType == Timeout
    }

    predicate EnoughTimeoutsAndWakeups(s: State) {
        // TODO: Fill this in!
        true
    }

    predicate ExistsIdleWorker(s: State, minWorkers: nat)
    requires |s.workers| == |s.workersCMView|
    {
        s.pendingW.Length + s.numActive < minWorkers ==> (exists i :: 0 <= i < |s.workers| && s.workers[i] == 0 && s.workersCMView[i] == 0)
    }

    predicate IsStabilizingScheduler(timeoutCM: nat, tSleep: nat, tWakeup: nat) {
        tWakeup + timeoutCM < tSleep
    }
    
    predicate EventIsValid(s: State, ev: Event)
    //reads ev
    {
        0 <= ev.location < |s.workers|
    }

    predicate StateIsValid(s: State)
    requires forall i :: 0 <= i < |s.workers| ==> s.workers[i] in {0, 1}
    {
        && s.numActive == getNumActive(s.workers)
    }

    /**** Useful functions ****/

    // function updateNumActive(s: State, ev: Event): nat
    // reads ev
    // requires EventIsValid(s, ev)
    // {
    //     match ev.evType {
    //         case TriggerSleep => (if s.workers[ev.location] == 1 then assert s.numActive == getNumActive(s.workers); assert s.numActive >= 1; s.numActive - 1 else s.numActive)
    //         case Sleep => (if s.workers[ev.location] == 1 then s.numActive - 1 else s.numActive)
    //         case Wakeup => (if s.workers[ev.location] == 0 then s.numActive + 1 else s.numActive)
    //         case Timeout => s.numActive
    //     }
    // }

    function getNumActive(workers: seq<nat>): (res: nat)
    requires forall i :: 0 <= i < |workers| ==> workers[i] in {0, 1}
    ensures (exists i :: 0 <= i < |workers| && workers[i] == 1) ==> res > 0
    {
        if |workers| == 0 then 0
        else (if workers[0] == 1 then assert exists i :: 0 <= i < |workers| && workers[i] == 1; 1 else 0) + getNumActive(workers[1..])
    }

    // function pickAvailableWorker(workers: seq<nat>): (res: nat)
    // ensures 0 < |workers| ==> 0 <= res < |workers|
    // {
    //     // A function that picks the first (index order) worker that the CM deems idle.
    //     //      1. Inputs:
    //     //          a. workers: the workers' state as perceived by the CM.
    //     //      2. Output:
    //     //          a. An index corresponding to a worker.
    //     if |workers| == 0 then 0
    //     else if workers[0] == 0 then 0
    //     else 1 + pickAvailableWorker(workers[1..])
    // }

    method pickAvailableWorker(workers: seq<nat>) returns (idx: int)
    requires 0 < |workers|
    // requires exists i :: 0 <= i < |workers| && workers[i] == 0
    ensures 0 <= idx < |workers|
    // ensures workers[idx] == 0
    {
        // idx := 0;
        // while idx < |workers|
        // invariant 0 <= idx <= |workers|
        // //invariant forall j :: 0 <= j < idx ==> workers[j] == 0
        // //invariant exists i :: idx <= i < |workers| && workers[i] == 1
        // {
        //     if workers[idx] == 0 { return idx; }
        //     idx := idx + 1;
        // }

        idx := 0;
        var i := 0;
        var found := false;
        while i < |workers| && !found
        invariant 0 <= i <= |workers|
        //invariant !found ==> forall j :: 0 <= j < i ==> workers[j] == 0
        invariant found ==> 1 <= i
        //invariant found ==> workers[i - 1] == 0
        {
            if workers[i] == 0 { found := true; }
            i := i + 1;
        }
        //assert found;
        //assert found ==> (workers[i - 1] == 0 && 1 <= i);
        if found { idx := i - 1; }
    }
    
    /**** Lemmas ****/
    
    lemma EventTypeEqualityIsTransitive(arr: array<Event>)
    requires forall i :: 0 <= i < arr.Length - 1 ==> arr[i].evType == arr[i + 1].evType
    ensures forall i, j :: 0 <= i <= arr.Length - 1 && 0 <= j <= arr.Length - 1 ==> arr[i].evType == arr[j].evType
    {
        var i := 0;
        while i <= arr.Length - 1
        invariant 0 <= i <= arr.Length
        invariant 0 < i ==> arr[i - 1].evType == arr[0].evType
        invariant 0 < arr.Length ==> forall j :: 0 <= j < i ==> arr[j].evType == arr[0].evType
        {
            i := i + 1;
            assert i <= arr.Length - 1 ==> arr[i - 1].evType == arr[i].evType;
            assert arr[i - 1].evType == arr[0].evType;
        }
    }

    lemma GetNumActiveIsDistributive(a: seq<nat>, b: seq<nat>)
    requires forall i :: 0 <= i < |a| ==> a[i] in {0, 1}
    requires forall i :: 0 <= i < |b| ==> b[i] in {0, 1}
    ensures getNumActive(a + b) == getNumActive(a) + getNumActive(b)
    {
        if a == [] {
            assert a + b == b;
        } else {
            GetNumActiveIsDistributive(a[1..], b);
            assert a + b == [a[0]] + (a[1..] + b);
        }
    }
    
    /**** Event handlers and auxiliary methods ****/

    method AddToPending(arr: array<Event>, ev: Event, numWorkers: nat) returns (newArr: array<Event>)
    requires 0 <= ev.location < numWorkers
    requires forall i :: 0 <= i < arr.Length ==> 0 <= arr[i].location < numWorkers
    requires arr.Length != 0 ==> arr[0].evType == ev.evType
    requires EventsAreSorted(arr)
    requires forall i :: 0 <= i < arr.Length - 1 ==> arr[i].evType == arr[i + 1].evType


    ensures EventsAreSorted(newArr)
    ensures forall i :: 0 <= i < newArr.Length ==> 0 <= newArr[i].location < numWorkers
    ensures forall i :: 0 <= i < newArr.Length - 1 ==> newArr[i].evType == newArr[i + 1].evType
    ensures newArr.Length > 0
    ensures newArr[0].evType == ev.evType
    ensures newArr.Length == arr.Length + 1
    {
        var i := 0;
        var iStar := 0;
        newArr := new Event[arr.Length + 1];
        
        while i <= arr.Length - 1 && arr[i].time < ev.time
        invariant 0 <= i <= arr.Length
        invariant 0 <= i <= newArr.Length - 1
        invariant forall j :: 0 <= j <= i - 1 ==> newArr[j] == arr[j]
        invariant forall j :: 0 <= j <= i - 1 ==> arr[j].time < ev.time
        invariant forall j :: 0 <= j < i - 1 ==> newArr[j].time <= newArr[j + 1].time
        invariant forall j :: 0 <= j < i - 1 ==> newArr[j].evType == newArr[j + 1].evType
        {
            newArr[i] := arr[i];
            i := i + 1;
        }
        iStar := i;
        assert (iStar > 0 && arr.Length != 0) ==> newArr[0].evType == arr[0].evType == ev.evType;
        assert forall j :: 0 <= j <= iStar - 1 ==> 0 <= newArr[j].location < numWorkers;

        assert forall j :: 0 <= j < iStar - 1 ==> newArr[j].evType == newArr[j + 1].evType;
        
        assert forall j :: 0 <= j < iStar - 1 ==> newArr[j].time <= newArr[j + 1].time;
        assert 0 < iStar ==> newArr[iStar - 1].time < ev.time;
        assert iStar < arr.Length ==> arr[iStar].time >= ev.time;

        newArr[iStar] := ev;
        assert iStar == 0 ==> newArr[0].evType == ev.evType;
        assert arr.Length == 0 ==> iStar == 0;
        
        assert 0 <= newArr[iStar].location < numWorkers;

        assert 0 < iStar ==> arr[0].evType == ev.evType;
        assert 0 < iStar ==> newArr[iStar - 1] == arr[iStar - 1];
        assert 0 < iStar ==> 0 < arr.Length;
        EventTypeEqualityIsTransitive(arr);
        assert 0 < iStar ==> arr[0].evType == arr[iStar - 1].evType;
        assert 0 < iStar ==> arr[0].evType == newArr[iStar - 1].evType;
        assert 0 < iStar ==> newArr[iStar - 1].evType == newArr[iStar].evType;
        
        assert 0 < iStar ==> newArr[iStar - 1].time <= newArr[iStar].time;
        i := iStar + 1;

        while i <= arr.Length
        invariant 0 < i <= arr.Length + 1
        invariant newArr[iStar] == ev
        //invariant iStar >= 0
        invariant forall j :: 0 <= j <= iStar - 1 ==> 0 <= newArr[j].location < numWorkers;
        invariant forall j :: 0 <= j < iStar - 1 ==> newArr[j].time <= newArr[j + 1].time
        invariant 0 < iStar ==> newArr[iStar - 1].time <= newArr[iStar].time
        invariant forall j :: iStar + 1 <= j < i ==> newArr[j] == arr[j - 1]
        invariant forall j :: iStar + 1 <= j < i - 1 ==> newArr[j].time <= newArr[j + 1].time
        invariant forall j :: 0 <= j < iStar - 1 ==> newArr[j].evType == newArr[j + 1].evType
        invariant 0 < iStar ==> newArr[iStar - 1].evType == newArr[iStar].evType
        invariant forall j :: iStar + 1 <= j < i - 1 ==> newArr[j].evType == newArr[j + 1].evType
        invariant (iStar > 0 && arr.Length != 0) ==> newArr[0].evType == arr[0].evType == ev.evType
        invariant iStar == 0 ==> newArr[0].evType == ev.evType
        invariant arr.Length == 0 ==> iStar == 0
        {
            newArr[i] := arr[i - 1];
            i := i + 1;
        }
        assert forall j :: 0 <= j <= iStar - 1 ==> 0 <= newArr[j].location < numWorkers;
        assert 0 <= newArr[iStar].location < numWorkers;
        assert forall j :: iStar + 1 <= j < newArr.Length ==> 0 <= newArr[j].location < numWorkers;
        //assert forall j :: (0 <= j < iStar - 1) || j == iStar || (iStar + 1 <= j < newArr.Length) ==> 0 <= newArr[j].location < numWorkers;
        //assert 0 <= iStar < newArr.Length;
        //assert forall j :: 0 <= j < newArr.Length ==> ((0 <= j < iStar - 1) || j == iStar || (iStar + 1 <= j < newArr.Length));
        assert forall j :: 0 <= j < newArr.Length ==> 0 <= newArr[j].location < numWorkers;
        
        assert forall j :: 0 <= j < iStar - 1 ==> newArr[j].evType == newArr[j + 1].evType;
        assert 0 < iStar ==> newArr[iStar - 1].evType == newArr[iStar].evType;
        assert iStar < arr.Length ==> newArr[iStar].evType == newArr[iStar + 1].evType;
        assert forall j :: iStar + 1 <= j < newArr.Length - 1 ==> newArr[j].evType == newArr[j + 1].evType;
        
        
        assert newArr[iStar] == ev;
        assert forall j :: 0 <= j < iStar - 1 ==> newArr[j].time <= newArr[j + 1].time;

        assert 0 < iStar ==> newArr[iStar - 1].time <= newArr[iStar].time;
        assert iStar < arr.Length ==> newArr[iStar].time <= newArr[iStar + 1].time;
        assert 0 < iStar < arr.Length ==> (forall j :: 0 <= j <= arr.Length - 1 ==> newArr[j].time <= newArr[j + 1].time);

        assert ((iStar > 0 && arr.Length != 0) || iStar == 0 || arr.Length == 0) ==> newArr[0].evType == ev.evType;
    }

    method GetNewCMView(view: seq<nat>, sleepWorker: nat, wakeupWorker: nat) returns (newView: seq<nat>)
    // This method takes in the current CM view and a pair of sleep and wakeup Events,
    // and returns an updated CM view where the sleeping worker is now deemed idle, and
    // the awakening worker active.
    //      1. Inputs:
    //          a. view: the current CM view.
    //          b. sleepWorker: the sleeping worker.
    //          c. wakeupWorker: the awakening worker.
    //      2. Outputs:
    //          a. newView: the resulting CM view.
    requires 0 < |view|
    requires forall i :: 0 <= i < |view| ==> view[i] in {0, 1}
    ensures 0 < |newView|
    ensures |newView| == |view|
    ensures forall i :: 0 <= i < |newView| ==> newView[i] in {0, 1}
    {
        var newViewArray := new nat[|view|];
        forall i | 0 <= i < |view| {
            newViewArray[i] := (if i == sleepWorker then 0 else if i == wakeupWorker then 1 else view[i]);
        }
        newView := newViewArray[..];
    }
    
    method HandleTriggerSleep(s: State, ev: Event) returns (s': State)
    requires ev.evType == TriggerSleep
    requires StateTypeChecks(s)
    requires forall i :: 0 <= i <= s.pendingTS.Length - 1 ==> 0 <= s.pendingTS[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingS.Length - 1 ==> 0 <= s.pendingS[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingW.Length - 1 ==> 0 <= s.pendingW[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingT.Length - 1 ==> 0 <= s.pendingT[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingTS.Length - 1 ==> s.pendingTS[i].evType == TriggerSleep
    requires forall i :: 0 <= i <= s.pendingS.Length - 1 ==> s.pendingS[i].evType == Sleep
    requires forall i :: 0 <= i <= s.pendingW.Length - 1 ==> s.pendingW[i].evType == Wakeup
    requires forall i :: 0 <= i <= s.pendingT.Length - 1 ==> s.pendingT[i].evType == Timeout
    requires EventsAreSorted(s.pendingTS)
    requires EventsAreSorted(s.pendingS)
    requires EventsAreSorted(s.pendingW)
    requires EventsAreSorted(s.pendingT)
    //requires StateIsValid(s)
    requires EventIsValid(s, ev)
    requires 0 < |s.workers| && 0 < |s.workersCMView|
    requires |s.workers| == |s.workersCMView|
    requires 0 <= s.cursorTS <= s.pendingTS.Length - 1
    requires 0 <= s.cursorS <= s.pendingS.Length
    requires 0 <= s.cursorW <= s.pendingW.Length
    requires 0 <= s.cursorT <= s.pendingT.Length
    requires s.numActive == getNumActive(s.workers)
    

    ensures StateTypeChecks(s')
    ensures forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> 0 <= s'.pendingTS[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> 0 <= s'.pendingS[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> 0 <= s'.pendingW[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> 0 <= s'.pendingT[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> s'.pendingTS[i].evType == TriggerSleep
    ensures forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> s'.pendingS[i].evType == Sleep
    ensures forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> s'.pendingW[i].evType == Wakeup
    ensures forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> s'.pendingT[i].evType == Timeout

    ensures EventsAreSorted(s'.pendingTS)
    ensures EventsAreSorted(s'.pendingS)
    ensures EventsAreSorted(s'.pendingW)
    ensures EventsAreSorted(s'.pendingT)
    ensures 0 < |s'.workers| && 0 < |s'.workersCMView|
    ensures |s'.workers| == |s'.workersCMView|
    ensures 0 <= s'.cursorTS <= s'.pendingTS.Length
    ensures 0 <= s'.cursorS <= s'.pendingS.Length
    ensures 0 <= s'.cursorW <= s'.pendingW.Length
    ensures 0 <= s'.cursorT <= s'.pendingT.Length
    ensures s'.pendingTS == s.pendingTS
    ensures s'.cursorTS == s.cursorTS + 1
    ensures s'.numActive == getNumActive(s'.workers)
    ensures s.workers[ev.location] == 1 ==> s'.numActive == s.numActive - 1
    ensures s.workers[ev.location] == 0 ==> s'.numActive == s.numActive
    {
        var newWorkersArr := new nat[|s.workers|];
        var newNumActive := s.numActive;
        if s.workers[ev.location] == 1 {
            assert getNumActive(s.workers) > 0;
            assert s.numActive > 0;
            newNumActive := newNumActive - 1;
            assert newNumActive == s.numActive - 1;
        } else {
            assert newNumActive == s.numActive;
        }
        assert s.workers[ev.location] == 1 ==> newNumActive == s.numActive - 1;
        assert s.workers[ev.location] == 0 ==> newNumActive == s.numActive;
        // forall i | 0 <= i < |s.workers|
        // //invariant (i < ev.location ==> (forall j :: 0 <= j < i ==> newWorkersArr[j] == s.workers[j])) && (i > ev.location ==> (forall j :: 0 <= j < i ==> newWorkersArr[j] == s.workers[j]))
        // {
        //     newWorkersArr[i] := (if i == ev.location then 0 else s.workers[i]);
        // }
        var i := 0;
        while i < |s.workers|
        invariant 0 <= i <= |s.workers|
        invariant forall j :: 0 <= j < i && j != ev.location ==> newWorkersArr[j] == s.workers[j]
        invariant forall j :: 0 <= j < i && j == ev.location ==> (s.workers[j] == 1 ==> newWorkersArr[j] == s.workers[j] - 1) && (s.workers[j] == 0 ==> newWorkersArr[j] == s.workers[j])
        invariant forall j :: 0 <= j < i ==> newWorkersArr[j] in {0, 1}
        invariant s.workers[ev.location] == 1 ==> newNumActive == s.numActive - 1
        invariant s.workers[ev.location] == 0 ==> newNumActive == s.numActive
        {
            if i == ev.location {
                newWorkersArr[i] := 0;
            } else {
                newWorkersArr[i] := s.workers[i];
            }
            i := i + 1;
        }
        GetNumActiveIsDistributive(newWorkersArr[0..ev.location], newWorkersArr[ev.location..]);
        GetNumActiveIsDistributive([newWorkersArr[ev.location]], newWorkersArr[ev.location + 1..]);
        assert newWorkersArr[..] == newWorkersArr[0..ev.location] + newWorkersArr[ev.location..];
        assert newWorkersArr[ev.location..] == [newWorkersArr[ev.location]] + newWorkersArr[ev.location + 1..];
        GetNumActiveIsDistributive(s.workers[0..ev.location], s.workers[ev.location..]);
        GetNumActiveIsDistributive([s.workers[ev.location]], s.workers[ev.location + 1..]);
        assert s.workers[..] == s.workers[0..ev.location] + s.workers[ev.location..];
        assert s.workers[ev.location..] == [s.workers[ev.location]] + s.workers[ev.location + 1..];
        
        assert getNumActive(newWorkersArr[..]) == getNumActive(newWorkersArr[0..ev.location]) + getNumActive([newWorkersArr[ev.location]]) + getNumActive(newWorkersArr[ev.location + 1..]);
        assert getNumActive(s.workers) == getNumActive(s.workers[0..ev.location]) + getNumActive([s.workers[ev.location]]) + getNumActive(s.workers[ev.location + 1..]);
        assert newWorkersArr[0..ev.location] == s.workers[0..ev.location];
        assert newWorkersArr[ev.location + 1..] == s.workers[ev.location + 1..];
        assert getNumActive(newWorkersArr[0..ev.location]) == getNumActive(s.workers[0..ev.location]);
        //assert getNumActive(newWorkersArr[ev.location + 1..]) == getNumActive(s.workers[ev.location + 1..]);
        assert s.workers[ev.location] == 1 ==> getNumActive(newWorkersArr[..]) == getNumActive(s.workers) - 1;
        
        s' := State(s.time, newWorkersArr[..], s.workersCMView, newNumActive, s.pendingTS, s.pendingS, s.pendingW, s.pendingT, s.cursorTS + 1, s.cursorS, s.cursorW, s.cursorT);
    }

    method HandleSleep(s: State, ev: Event) returns (s': State)
    requires ev.evType == Sleep
    requires StateTypeChecks(s)
    requires forall i :: 0 <= i <= s.pendingTS.Length - 1 ==> 0 <= s.pendingTS[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingS.Length - 1 ==> 0 <= s.pendingS[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingW.Length - 1 ==> 0 <= s.pendingW[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingT.Length - 1 ==> 0 <= s.pendingT[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingTS.Length - 1 ==> s.pendingTS[i].evType == TriggerSleep
    requires forall i :: 0 <= i <= s.pendingS.Length - 1 ==> s.pendingS[i].evType == Sleep
    requires forall i :: 0 <= i <= s.pendingW.Length - 1 ==> s.pendingW[i].evType == Wakeup
    requires forall i :: 0 <= i <= s.pendingT.Length - 1 ==> s.pendingT[i].evType == Timeout
    requires EventsAreSorted(s.pendingTS)
    requires EventsAreSorted(s.pendingS)
    requires EventsAreSorted(s.pendingW)
    requires EventsAreSorted(s.pendingT)
    //requires StateIsValid(s)
    requires EventIsValid(s, ev)
    requires 0 < |s.workers| && 0 < |s.workersCMView|
    requires |s.workers| == |s.workersCMView|
    requires 0 <= s.cursorTS <= s.pendingTS.Length
    requires 0 <= s.cursorS <= s.pendingS.Length - 1
    requires 0 <= s.cursorW <= s.pendingW.Length
    requires 0 <= s.cursorT <= s.pendingT.Length
    requires s.numActive == getNumActive(s.workers)

    ensures StateTypeChecks(s')
    ensures forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> 0 <= s'.pendingTS[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> 0 <= s'.pendingS[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> 0 <= s'.pendingW[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> 0 <= s'.pendingT[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> s'.pendingTS[i].evType == TriggerSleep
    ensures forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> s'.pendingS[i].evType == Sleep
    ensures forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> s'.pendingW[i].evType == Wakeup
    ensures forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> s'.pendingT[i].evType == Timeout

    ensures EventsAreSorted(s'.pendingTS)
    ensures EventsAreSorted(s'.pendingS)
    ensures EventsAreSorted(s'.pendingW)
    ensures EventsAreSorted(s'.pendingT)
    ensures 0 < |s'.workers| && 0 < |s'.workersCMView|
    ensures |s'.workers| == |s'.workersCMView|
    ensures 0 <= s'.cursorTS <= s'.pendingTS.Length
    ensures 0 <= s'.cursorS <= s'.pendingS.Length
    ensures 0 <= s'.cursorW <= s'.pendingW.Length
    ensures 0 <= s'.cursorT <= s'.pendingT.Length
    ensures s'.pendingTS == s.pendingTS
    ensures s'.pendingS == s.pendingS
    ensures s'.cursorS == s.cursorS + 1
    ensures s'.numActive == getNumActive(s'.workers)
    ensures s.workers[ev.location] == 1 ==> s'.numActive == s.numActive - 1
    ensures s.workers[ev.location] == 0 ==> s'.numActive == s.numActive
    {
        var newWorkersArr := new nat[|s.workers|];
        var newNumActive := s.numActive;
        if s.workers[ev.location] == 1 {
            assert getNumActive(s.workers) > 0;
            assert s.numActive > 0;
            newNumActive := newNumActive - 1;
            assert newNumActive == s.numActive - 1;
        } else {
            assert newNumActive == s.numActive;
        }
        assert s.workers[ev.location] == 1 ==> newNumActive == s.numActive - 1;
        assert s.workers[ev.location] == 0 ==> newNumActive == s.numActive;
        // forall i | 0 <= i < |s.workers| {
        //     newWorkersArr[i] := (if i == ev.location then 0 else s.workers[i]);
        // }
        var i := 0;
        while i < |s.workers|
        invariant 0 <= i <= |s.workers|
        invariant forall j :: 0 <= j < i && j != ev.location ==> newWorkersArr[j] == s.workers[j]
        invariant forall j :: 0 <= j < i && j == ev.location ==> (s.workers[j] == 1 ==> newWorkersArr[j] == s.workers[j] - 1) && (s.workers[j] == 0 ==> newWorkersArr[j] == s.workers[j])
        invariant forall j :: 0 <= j < i ==> newWorkersArr[j] in {0, 1}
        invariant s.workers[ev.location] == 1 ==> newNumActive == s.numActive - 1
        invariant s.workers[ev.location] == 0 ==> newNumActive == s.numActive
        {
            if i == ev.location {
                newWorkersArr[i] := 0;
            } else {
                newWorkersArr[i] := s.workers[i];
            }
            i := i + 1;
        }
        GetNumActiveIsDistributive(newWorkersArr[0..ev.location], newWorkersArr[ev.location..]);
        GetNumActiveIsDistributive([newWorkersArr[ev.location]], newWorkersArr[ev.location + 1..]);
        assert newWorkersArr[..] == newWorkersArr[0..ev.location] + newWorkersArr[ev.location..];
        assert newWorkersArr[ev.location..] == [newWorkersArr[ev.location]] + newWorkersArr[ev.location + 1..];
        GetNumActiveIsDistributive(s.workers[0..ev.location], s.workers[ev.location..]);
        GetNumActiveIsDistributive([s.workers[ev.location]], s.workers[ev.location + 1..]);
        assert s.workers[..] == s.workers[0..ev.location] + s.workers[ev.location..];
        assert s.workers[ev.location..] == [s.workers[ev.location]] + s.workers[ev.location + 1..];
        
        assert getNumActive(newWorkersArr[..]) == getNumActive(newWorkersArr[0..ev.location]) + getNumActive([newWorkersArr[ev.location]]) + getNumActive(newWorkersArr[ev.location + 1..]);
        assert getNumActive(s.workers) == getNumActive(s.workers[0..ev.location]) + getNumActive([s.workers[ev.location]]) + getNumActive(s.workers[ev.location + 1..]);
        assert newWorkersArr[0..ev.location] == s.workers[0..ev.location];
        assert newWorkersArr[ev.location + 1..] == s.workers[ev.location + 1..];
        assert getNumActive(newWorkersArr[0..ev.location]) == getNumActive(s.workers[0..ev.location]);
        //assert getNumActive(newWorkersArr[ev.location + 1..]) == getNumActive(s.workers[ev.location + 1..]);
        assert s.workers[ev.location] == 1 ==> getNumActive(newWorkersArr[..]) == getNumActive(s.workers) - 1;
        s' := State(s.time, newWorkersArr[..], s.workersCMView, newNumActive, s.pendingTS, s.pendingS, s.pendingW, s.pendingT, s.cursorTS, s.cursorS + 1, s.cursorW, s.cursorT);
    }

    method HandleWakeup(s: State, ev: Event, timeoutCM: nat) returns (s': State)
    requires ev.evType == Wakeup
    requires StateTypeChecks(s)
    requires forall i :: 0 <= i <= s.pendingTS.Length - 1 ==> 0 <= s.pendingTS[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingS.Length - 1 ==> 0 <= s.pendingS[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingW.Length - 1 ==> 0 <= s.pendingW[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingT.Length - 1 ==> 0 <= s.pendingT[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingTS.Length - 1 ==> s.pendingTS[i].evType == TriggerSleep
    requires forall i :: 0 <= i <= s.pendingS.Length - 1 ==> s.pendingS[i].evType == Sleep
    requires forall i :: 0 <= i <= s.pendingW.Length - 1 ==> s.pendingW[i].evType == Wakeup
    requires forall i :: 0 <= i <= s.pendingT.Length - 1 ==> s.pendingT[i].evType == Timeout
    requires EventsAreSorted(s.pendingTS)
    requires EventsAreSorted(s.pendingS)
    requires EventsAreSorted(s.pendingW)
    requires EventsAreSorted(s.pendingT)
    //requires StateIsValid(s)
    requires EventIsValid(s, ev)
    requires timeoutCM > 0
    requires 0 < |s.workers| && 0 < |s.workersCMView|
    requires |s.workers| == |s.workersCMView|
    requires 0 <= s.cursorTS <= s.pendingTS.Length
    requires 0 <= s.cursorS <= s.pendingS.Length
    requires 0 <= s.cursorW <= s.pendingW.Length - 1
    requires 0 <= s.cursorT <= s.pendingT.Length
    requires s.numActive == getNumActive(s.workers)
    
    ensures StateTypeChecks(s')
    ensures forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> 0 <= s'.pendingTS[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> 0 <= s'.pendingS[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> 0 <= s'.pendingW[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> 0 <= s'.pendingT[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> s'.pendingTS[i].evType == TriggerSleep
    ensures forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> s'.pendingS[i].evType == Sleep
    ensures forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> s'.pendingW[i].evType == Wakeup
    ensures forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> s'.pendingT[i].evType == Timeout

    ensures EventsAreSorted(s'.pendingTS)
    ensures EventsAreSorted(s'.pendingS)
    ensures EventsAreSorted(s'.pendingW)
    ensures EventsAreSorted(s'.pendingT)
    ensures 0 < |s'.workers| && 0 < |s'.workersCMView|
    ensures |s'.workers| == |s'.workersCMView|
    ensures 0 <= s'.cursorTS <= s'.pendingTS.Length
    ensures 0 <= s'.cursorS <= s'.pendingS.Length
    ensures 0 <= s'.cursorW <= s'.pendingW.Length
    ensures 0 <= s'.cursorT <= s'.pendingT.Length
    ensures s'.pendingW == s.pendingW
    ensures s'.pendingTS == s.pendingTS
    ensures s'.pendingS == s.pendingS
    ensures s'.cursorW == s.cursorW + 1
    ensures s'.numActive == getNumActive(s'.workers)
    ensures s.workers[ev.location] == 1 ==> s'.numActive == s.numActive
    ensures s.workers[ev.location] == 0 ==> s'.numActive == s.numActive + 1
    {
        var newWorkersArr := new nat[|s.workers|];
        var newNumActive := s.numActive;
        if s.workers[ev.location] == 0 {
            newNumActive := newNumActive + 1;
            assert newNumActive == s.numActive + 1;
        } else {
            assert newNumActive == s.numActive;
        }
        assert s.workers[ev.location] == 1 ==> newNumActive == s.numActive;
        assert s.workers[ev.location] == 0 ==> newNumActive == s.numActive + 1;
        // forall i | 0 <= i < |s.workers| {
        //     newWorkersArr[i] := (if i == ev.location then 1 else s.workers[i]);
        // }
        var i := 0;
        while i < |s.workers|
        invariant 0 <= i <= |s.workers|
        invariant forall j :: 0 <= j < i && j != ev.location ==> newWorkersArr[j] == s.workers[j]
        invariant forall j :: 0 <= j < i && j == ev.location ==> (s.workers[j] == 1 ==> newWorkersArr[j] == s.workers[j]) && (s.workers[j] == 0 ==> newWorkersArr[j] == s.workers[j] + 1)
        invariant forall j :: 0 <= j < i ==> newWorkersArr[j] in {0, 1}
        invariant s.workers[ev.location] == 1 ==> newNumActive == s.numActive
        invariant s.workers[ev.location] == 0 ==> newNumActive == s.numActive + 1
        {
            if i == ev.location {
                newWorkersArr[i] := 1;
            } else {
                newWorkersArr[i] := s.workers[i];
            }
            i := i + 1;
        }
        GetNumActiveIsDistributive(newWorkersArr[0..ev.location], newWorkersArr[ev.location..]);
        GetNumActiveIsDistributive([newWorkersArr[ev.location]], newWorkersArr[ev.location + 1..]);
        assert newWorkersArr[..] == newWorkersArr[0..ev.location] + newWorkersArr[ev.location..];
        assert newWorkersArr[ev.location..] == [newWorkersArr[ev.location]] + newWorkersArr[ev.location + 1..];
        GetNumActiveIsDistributive(s.workers[0..ev.location], s.workers[ev.location..]);
        GetNumActiveIsDistributive([s.workers[ev.location]], s.workers[ev.location + 1..]);
        assert s.workers[..] == s.workers[0..ev.location] + s.workers[ev.location..];
        assert s.workers[ev.location..] == [s.workers[ev.location]] + s.workers[ev.location + 1..];
        
        assert getNumActive(newWorkersArr[..]) == getNumActive(newWorkersArr[0..ev.location]) + getNumActive([newWorkersArr[ev.location]]) + getNumActive(newWorkersArr[ev.location + 1..]);
        assert getNumActive(s.workers) == getNumActive(s.workers[0..ev.location]) + getNumActive([s.workers[ev.location]]) + getNumActive(s.workers[ev.location + 1..]);
        assert newWorkersArr[0..ev.location] == s.workers[0..ev.location];
        assert newWorkersArr[ev.location + 1..] == s.workers[ev.location + 1..];
        assert getNumActive(newWorkersArr[0..ev.location]) == getNumActive(s.workers[0..ev.location]);
        //assert getNumActive(newWorkersArr[ev.location + 1..]) == getNumActive(s.workers[ev.location + 1..]);
        assert s.workers[ev.location] == 0 ==> getNumActive(newWorkersArr[..]) == getNumActive(s.workers) + 1;

        var newEv: Event := Event(Timeout, s.time + timeoutCM, ev.location);
        assert newEv.location == ev.location <= |s.workers| - 1;
        var newPendingT := AddToPending(s.pendingT, newEv, |s.workers|);
        assert forall i :: 0 <= i < newPendingT.Length ==> newPendingT[i].location < |s.workers|;
        s' := State(s.time, newWorkersArr[..], s.workersCMView, newNumActive, s.pendingTS, s.pendingS, s.pendingW, newPendingT, s.cursorTS, s.cursorS, s.cursorW + 1, s.cursorT);
        assert |s'.workers| == |s.workers|;
        assert s'.pendingT == newPendingT;
               //forall i :: 0 <= i <= arr.Length - 1 ==> arr[i].location <= len - 1
        assert forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> s'.pendingT[i].location <= |s'.workers| - 1;
        //assert s'.pendingT[0].evType == newEv.evType == Timeout;
        EventTypeEqualityIsTransitive(s'.pendingT);
        //assert forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> s'.pendingT[i].evType == s'.pendingT[0].evType;
        assert forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> s'.pendingT[i].evType == Timeout;
        assert PendingTimeoutsTypeCheck(s'.pendingT, |s'.workers|);
    }

    method HandleTimeout(s: State, ev: Event, timeoutCM: nat, tSleep: nat, tWakeup: nat, minWorkers: nat) returns (s': State)
    requires ev.evType == Timeout
    requires StateTypeChecks(s)
    requires forall i :: 0 <= i <= s.pendingTS.Length - 1 ==> 0 <= s.pendingTS[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingS.Length - 1 ==> 0 <= s.pendingS[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingW.Length - 1 ==> 0 <= s.pendingW[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingT.Length - 1 ==> 0 <= s.pendingT[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingTS.Length - 1 ==> s.pendingTS[i].evType == TriggerSleep
    requires forall i :: 0 <= i <= s.pendingS.Length - 1 ==> s.pendingS[i].evType == Sleep
    requires forall i :: 0 <= i <= s.pendingW.Length - 1 ==> s.pendingW[i].evType == Wakeup
    requires forall i :: 0 <= i <= s.pendingT.Length - 1 ==> s.pendingT[i].evType == Timeout
    requires EventsAreSorted(s.pendingTS)
    requires EventsAreSorted(s.pendingS)
    requires EventsAreSorted(s.pendingW)
    requires EventsAreSorted(s.pendingT)
    //requires StateIsValid(s)
    requires EventIsValid(s, ev)
    requires tSleep > 0 && tWakeup > 0
    requires minWorkers > 0
    requires 0 < |s.workers| && 0 < |s.workersCMView|
    requires |s.workers| == |s.workersCMView|
    requires 0 <= s.cursorTS <= s.pendingTS.Length
    requires 0 <= s.cursorS <= s.pendingS.Length
    requires 0 <= s.cursorW <= s.pendingW.Length
    requires 0 <= s.cursorT <= s.pendingT.Length - 1
    requires s.numActive == getNumActive(s.workers)

    ensures StateTypeChecks(s')
    ensures forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> 0 <= s'.pendingTS[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> 0 <= s'.pendingS[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> 0 <= s'.pendingW[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> 0 <= s'.pendingT[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> s'.pendingTS[i].evType == TriggerSleep
    ensures forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> s'.pendingS[i].evType == Sleep
    ensures forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> s'.pendingW[i].evType == Wakeup
    ensures forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> s'.pendingT[i].evType == Timeout

    ensures EventsAreSorted(s'.pendingTS)
    ensures EventsAreSorted(s'.pendingS)
    ensures EventsAreSorted(s'.pendingW)
    ensures EventsAreSorted(s'.pendingT)
    ensures 0 < |s'.workers| && 0 < |s'.workersCMView|
    ensures |s'.workers| == |s'.workersCMView|
    ensures 0 <= s'.cursorTS <= s'.pendingTS.Length
    ensures 0 <= s'.cursorS <= s'.pendingS.Length
    ensures 0 <= s'.cursorW <= s'.pendingW.Length
    ensures 0 <= s'.cursorT <= s'.pendingT.Length
    ensures s'.pendingTS == s.pendingTS
    ensures s.pendingT.Length <= s'.pendingT.Length
    ensures s.pendingS.Length <= s'.pendingS.Length
    ensures s.pendingW.Length <= s'.pendingW.Length
    ensures s'.cursorT == s.cursorT + 1
    ensures s'.numActive == getNumActive(s'.workers)
    ensures s'.numActive == s.numActive
    {
        if s.numActive < minWorkers {
            var wakeupWorker := pickAvailableWorker(s.workersCMView);
            var sleepEvent := Event(Sleep, s.time + tSleep, ev.location);
            assert sleepEvent.location <= |s.workers| - 1;
            var wakeupEvent := Event(Wakeup, s.time + tWakeup, wakeupWorker);
            var newPendingS := AddToPending(s.pendingS, sleepEvent, |s.workers|);
            assert newPendingS[0].evType == Sleep;
            EventTypeEqualityIsTransitive(newPendingS);
            assert forall i :: 0 <= i <= newPendingS.Length - 1 ==> newPendingS[i].evType == Sleep;
            assert forall i :: 0 <= i < newPendingS.Length ==> newPendingS[i].location < |s.workers|;
            var newPendingW := AddToPending(s.pendingW, wakeupEvent, |s.workers|);
            EventTypeEqualityIsTransitive(newPendingW);
            var newWorkersCMView := GetNewCMView(s.workersCMView, ev.location, wakeupWorker);
            s' := State(s.time, s.workers, newWorkersCMView, s.numActive, s.pendingTS, newPendingS, newPendingW, s.pendingT, s.cursorTS, s.cursorS, s.cursorW, s.cursorT + 1);
            assert |s'.workers| == |s.workers|;
            assert |s'.workersCMView| == |s.workersCMView|;
            assert forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> s'.pendingS[i].location <= |s'.workers| - 1;
            assert forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> s'.pendingW[i].location <= |s'.workers| - 1;
            assert forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> s'.pendingTS[i].location <= |s'.workers| - 1;
            assert forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> s'.pendingT[i].location <= |s'.workers| - 1;
            assert forall i :: 0 <= i <= newPendingS.Length - 1 ==> newPendingS[i].location <= |s'.workers| - 1;
        } else {
            var timeoutEvent := Event(Timeout, s.time + timeoutCM, ev.location);
            var newPendingT := AddToPending(s.pendingT, timeoutEvent, |s.workers|);
            EventTypeEqualityIsTransitive(newPendingT);
            s' := State(s.time, s.workers, s.workersCMView, s.numActive, s.pendingTS, s.pendingS, s.pendingW, newPendingT, s.cursorTS, s.cursorS, s.cursorW, s.cursorT + 1);
            assert |s'.workers| == |s.workers|;
            assert |s'.workersCMView| == |s.workersCMView|;
            assert forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> s'.pendingS[i].location <= |s'.workers| - 1;
            assert forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> s'.pendingW[i].location <= |s'.workers| - 1;
            assert forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> s'.pendingTS[i].location <= |s'.workers| - 1;
            assert forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> s'.pendingT[i].location <= |s'.workers| - 1;
            //assert PendingSleepsTypeCheck(s'.pendingS, |s'.workers|);
        }
        assert forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> s'.pendingS[i].location <= |s'.workers| - 1;
        assert forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> s'.pendingW[i].location <= |s'.workers| - 1;
        assert forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> s'.pendingTS[i].location <= |s'.workers| - 1;
        assert forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> s'.pendingT[i].location <= |s'.workers| - 1;
        //assert PendingSleepsTypeCheck(s'.pendingS, |s'.workers|);
        //assert StateTypeChecks(s');
    }
    
    method TakeStep(s: State, minWorkers: nat, timeoutCM: nat, tSleep: nat, tWakeup: nat) returns (s': State)
    requires EventsAreSorted(s.pendingTS)
    requires EventsAreSorted(s.pendingS)
    requires EventsAreSorted(s.pendingW)
    requires EventsAreSorted(s.pendingT)
    
    requires StateTypeChecks(s)
    requires forall i :: 0 <= i <= s.pendingTS.Length - 1 ==> 0 <= s.pendingTS[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingS.Length - 1 ==> 0 <= s.pendingS[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingW.Length - 1 ==> 0 <= s.pendingW[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingT.Length - 1 ==> 0 <= s.pendingT[i].location <= |s.workers| - 1
    requires forall i :: 0 <= i <= s.pendingTS.Length - 1 ==> s.pendingTS[i].evType == TriggerSleep
    requires forall i :: 0 <= i <= s.pendingS.Length - 1 ==> s.pendingS[i].evType == Sleep
    requires forall i :: 0 <= i <= s.pendingW.Length - 1 ==> s.pendingW[i].evType == Wakeup
    requires forall i :: 0 <= i <= s.pendingT.Length - 1 ==> s.pendingT[i].evType == Timeout

    requires 0 < |s.workers| && 0 < |s.workersCMView|
    requires |s.workers| == |s.workersCMView|
    //requires StateIsValid(s)
    requires 0 <= s.cursorTS <= s.pendingTS.Length
    requires 0 <= s.cursorS <= s.pendingS.Length
    requires 0 <= s.cursorW <= s.pendingW.Length
    requires 0 <= s.cursorT <= s.pendingT.Length
    requires timeoutCM > 0 && tSleep > 0 && tWakeup > 0
    requires minWorkers > 0
    requires s.numActive == getNumActive(s.workers)
    
    ensures StateTypeChecks(s')
    ensures forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> 0 <= s'.pendingTS[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> 0 <= s'.pendingS[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> 0 <= s'.pendingW[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> 0 <= s'.pendingT[i].location <= |s'.workers| - 1
    ensures forall i :: 0 <= i <= s'.pendingTS.Length - 1 ==> s'.pendingTS[i].evType == TriggerSleep
    ensures forall i :: 0 <= i <= s'.pendingS.Length - 1 ==> s'.pendingS[i].evType == Sleep
    ensures forall i :: 0 <= i <= s'.pendingW.Length - 1 ==> s'.pendingW[i].evType == Wakeup
    ensures forall i :: 0 <= i <= s'.pendingT.Length - 1 ==> s'.pendingT[i].evType == Timeout

    ensures s.pendingTS == s'.pendingTS
    ensures s'.time == s.time + 1

    ensures EventsAreSorted(s'.pendingTS)
    ensures EventsAreSorted(s'.pendingS)
    ensures EventsAreSorted(s'.pendingW)
    ensures EventsAreSorted(s'.pendingT)
    ensures 0 < |s'.workers| && 0 < |s'.workersCMView|
    ensures |s'.workers| == |s'.workersCMView|

    ensures 0 <= s'.cursorTS <= s'.pendingTS.Length
    ensures 0 <= s'.cursorS <= s'.pendingS.Length
    ensures 0 <= s'.cursorW <= s'.pendingW.Length
    ensures 0 <= s'.cursorT <= s'.pendingT.Length
    ensures s'.numActive == getNumActive(s'.workers)
    {
        // var tmpState := s;
        // var isTimeToTick := true;

        // if s.cursorTS <= s.pendingTS.Length - 1 && s.pendingTS[s.cursorTS].time == s.time {
        //     tmpState := HandleTriggerSleep(s, s.pendingTS[s.cursorTS]);
        //     isTimeToTick := false;
        // } else if s.cursorS <= s.pendingS.Length - 1 && s.pendingS[s.cursorS].time == s.time {
        //     tmpState := HandleSleep(s, s.pendingS[s.cursorS]);
        //     isTimeToTick := false;
        // } else if s.cursorW <= s.pendingW.Length - 1 && s.pendingW[s.cursorW].time == s.time {
        //     tmpState := HandleWakeup(s, s.pendingW[s.cursorW], timeoutCM);
        //     isTimeToTick := false;
        // } else if s.cursorT <= s.pendingT.Length - 1 && s.pendingT[s.cursorT].time == s.time {
        //     tmpState := HandleTimeout(s, s.pendingT[s.cursorT], timeoutCM, tSleep, tWakeup, minWorkers);
        //     isTimeToTick := false;
        // }
        // if isTimeToTick {
        //     s' := State(s.time + 1, tmpState.workers, tmpState.workersCMView, tmpState.numActive, tmpState.pendingTS, tmpState.pendingS, tmpState.pendingW, tmpState.pendingT, tmpState.cursorTS, tmpState.cursorS, tmpState.cursorW, tmpState.cursorT);
        // } else {
        //     s' := tmpState;
        // }

        var curr := s;
        var next := s;
        var cursorTS := curr.cursorTS;
        while cursorTS <= curr.pendingTS.Length - 1 && curr.time == curr.pendingTS[cursorTS].time
        decreases curr.pendingTS.Length - cursorTS
        invariant curr.pendingTS.Length == next.pendingTS.Length
        invariant cursorTS == curr.cursorTS
        invariant 0 <= cursorTS <= curr.pendingTS.Length
        invariant 0 <= cursorTS <= next.pendingTS.Length
        invariant 0 <= curr.cursorTS <= curr.pendingTS.Length
        invariant 0 <= curr.cursorS <= curr.pendingS.Length
        invariant 0 <= curr.cursorW <= curr.pendingW.Length
        invariant 0 <= curr.cursorT <= curr.pendingT.Length
        invariant 0 <= next.cursorTS <= next.pendingTS.Length
        invariant 0 <= next.cursorS <= next.pendingS.Length
        invariant 0 <= next.cursorW <= next.pendingW.Length
        invariant 0 <= next.cursorT <= next.pendingT.Length
        invariant EventsAreSorted(next.pendingTS)
        invariant EventsAreSorted(next.pendingS)
        invariant EventsAreSorted(next.pendingW)
        invariant EventsAreSorted(next.pendingT)
        invariant EventsAreSorted(curr.pendingTS)
        invariant EventsAreSorted(curr.pendingS)
        invariant EventsAreSorted(curr.pendingW)
        invariant EventsAreSorted(curr.pendingT)
        invariant StateTypeChecks(next)
        invariant StateTypeChecks(curr)
        invariant |curr.workers| == |curr.workersCMView|
        invariant |next.workers| == |next.workersCMView|
        invariant next.pendingTS == s.pendingTS
        invariant curr.pendingTS == s.pendingTS
        invariant curr == next
        invariant 0 < |next.workers| && 0 < |next.workersCMView|
        invariant 0 < |curr.workers| && 0 < |curr.workersCMView|
        
        invariant forall i :: 0 <= i <= curr.pendingTS.Length - 1 ==> 0 <= curr.pendingTS[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= curr.pendingS.Length - 1 ==> 0 <= curr.pendingS[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= curr.pendingW.Length - 1 ==> 0 <= curr.pendingW[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= curr.pendingT.Length - 1 ==> 0 <= curr.pendingT[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingTS.Length - 1 ==> 0 <= next.pendingTS[i].location <= |next.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingS.Length - 1 ==> 0 <= next.pendingS[i].location <= |next.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingW.Length - 1 ==> 0 <= next.pendingW[i].location <= |next.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingT.Length - 1 ==> 0 <= next.pendingT[i].location <= |next.workers| - 1

        invariant forall i :: 0 <= i <= curr.pendingTS.Length - 1 ==> curr.pendingTS[i].evType == TriggerSleep
        invariant forall i :: 0 <= i <= curr.pendingS.Length - 1 ==> curr.pendingS[i].evType == Sleep
        invariant forall i :: 0 <= i <= curr.pendingW.Length - 1 ==> curr.pendingW[i].evType == Wakeup
        invariant forall i :: 0 <= i <= curr.pendingT.Length - 1 ==> curr.pendingT[i].evType == Timeout
        invariant forall i :: 0 <= i <= next.pendingTS.Length - 1 ==> next.pendingTS[i].evType == TriggerSleep
        invariant forall i :: 0 <= i <= next.pendingS.Length - 1 ==> next.pendingS[i].evType == Sleep
        invariant forall i :: 0 <= i <= next.pendingW.Length - 1 ==> next.pendingW[i].evType == Wakeup
        invariant forall i :: 0 <= i <= next.pendingT.Length - 1 ==> next.pendingT[i].evType == Timeout

        invariant curr.numActive == getNumActive(curr.workers)
        invariant next.numActive == getNumActive(next.workers)
        {
            //curr := next;
            assert curr.pendingTS == s.pendingTS;
            assert 0 < |curr.workers| && 0 < |curr.workersCMView|;
            next := HandleTriggerSleep(curr, curr.pendingTS[cursorTS]);
            assert next.pendingTS == curr.pendingTS;
            curr := next;
            cursorTS := cursorTS + 1;
        }
        curr := next;
        var cursorS := curr.cursorS;
        while cursorS <= curr.pendingS.Length - 1 && curr.time == curr.pendingS[cursorS].time
        decreases curr.pendingS.Length - cursorS
        invariant cursorS == curr.cursorS
        invariant 0 <= cursorS <= curr.pendingS.Length
        invariant 0 <= cursorTS <= curr.pendingTS.Length
        invariant 0 <= cursorS <= next.pendingS.Length
        invariant 0 <= cursorTS <= next.pendingTS.Length
        invariant 0 <= curr.cursorTS <= curr.pendingTS.Length
        invariant 0 <= curr.cursorS <= curr.pendingS.Length
        invariant 0 <= curr.cursorW <= curr.pendingW.Length
        invariant 0 <= curr.cursorT <= curr.pendingT.Length
        invariant 0 <= next.cursorTS <= next.pendingTS.Length
        invariant 0 <= next.cursorS <= next.pendingS.Length
        invariant 0 <= next.cursorW <= next.pendingW.Length
        invariant 0 <= next.cursorT <= next.pendingT.Length
        invariant EventsAreSorted(next.pendingTS)
        invariant EventsAreSorted(next.pendingS)
        invariant EventsAreSorted(next.pendingW)
        invariant EventsAreSorted(next.pendingT)
        invariant EventsAreSorted(curr.pendingTS)
        invariant EventsAreSorted(curr.pendingS)
        invariant EventsAreSorted(curr.pendingW)
        invariant EventsAreSorted(curr.pendingT)
        invariant StateTypeChecks(next)
        invariant StateTypeChecks(curr)
        invariant |curr.workers| == |curr.workersCMView|
        invariant |next.workers| == |next.workersCMView|
        invariant next.pendingTS == s.pendingTS
        invariant curr.pendingTS == s.pendingTS
        invariant 0 < |next.workers| && 0 < |next.workersCMView|
        invariant 0 < |curr.workers| && 0 < |curr.workersCMView|
        
        invariant forall i :: 0 <= i <= curr.pendingTS.Length - 1 ==> 0 <= curr.pendingTS[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= curr.pendingS.Length - 1 ==> 0 <= curr.pendingS[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= curr.pendingW.Length - 1 ==> 0 <= curr.pendingW[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= curr.pendingT.Length - 1 ==> 0 <= curr.pendingT[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingTS.Length - 1 ==> 0 <= next.pendingTS[i].location <= |next.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingS.Length - 1 ==> 0 <= next.pendingS[i].location <= |next.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingW.Length - 1 ==> 0 <= next.pendingW[i].location <= |next.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingT.Length - 1 ==> 0 <= next.pendingT[i].location <= |next.workers| - 1
        
        invariant forall i :: 0 <= i <= curr.pendingTS.Length - 1 ==> curr.pendingTS[i].evType == TriggerSleep
        invariant forall i :: 0 <= i <= curr.pendingS.Length - 1 ==> curr.pendingS[i].evType == Sleep
        invariant forall i :: 0 <= i <= curr.pendingW.Length - 1 ==> curr.pendingW[i].evType == Wakeup
        invariant forall i :: 0 <= i <= curr.pendingT.Length - 1 ==> curr.pendingT[i].evType == Timeout
        invariant forall i :: 0 <= i <= next.pendingTS.Length - 1 ==> next.pendingTS[i].evType == TriggerSleep
        invariant forall i :: 0 <= i <= next.pendingS.Length - 1 ==> next.pendingS[i].evType == Sleep
        invariant forall i :: 0 <= i <= next.pendingW.Length - 1 ==> next.pendingW[i].evType == Wakeup
        invariant forall i :: 0 <= i <= next.pendingT.Length - 1 ==> next.pendingT[i].evType == Timeout

        invariant curr.numActive == getNumActive(curr.workers)
        invariant next.numActive == getNumActive(next.workers)
        {
            //curr := next;
            assert curr.pendingTS == s.pendingTS;
            assert 0 < |curr.workers| && 0 < |curr.workersCMView|;
            next := HandleSleep(curr, curr.pendingS[cursorS]);
            assert next.pendingTS == curr.pendingTS;
            curr := next;
            cursorS := cursorS + 1;
        }
        curr := next;
        var cursorW := curr.cursorW;
        while cursorW <= curr.pendingW.Length - 1 && curr.time == curr.pendingW[cursorW].time
        decreases curr.pendingW.Length - cursorW
        invariant cursorW == curr.cursorW
        invariant 0 <= cursorW <= curr.pendingW.Length
        invariant 0 <= cursorS <= curr.pendingS.Length
        invariant 0 <= cursorTS <= curr.pendingTS.Length
        invariant 0 <= cursorW <= next.pendingW.Length
        invariant 0 <= cursorS <= next.pendingS.Length
        invariant 0 <= cursorTS <= next.pendingTS.Length
        invariant 0 <= curr.cursorTS <= curr.pendingTS.Length
        invariant 0 <= curr.cursorS <= curr.pendingS.Length
        invariant 0 <= curr.cursorW <= curr.pendingW.Length
        invariant 0 <= curr.cursorT <= curr.pendingT.Length
        invariant 0 <= next.cursorTS <= next.pendingTS.Length
        invariant 0 <= next.cursorS <= next.pendingS.Length
        invariant 0 <= next.cursorW <= next.pendingW.Length
        invariant 0 <= next.cursorT <= next.pendingT.Length
        invariant EventsAreSorted(next.pendingTS)
        invariant EventsAreSorted(next.pendingS)
        invariant EventsAreSorted(next.pendingW)
        invariant EventsAreSorted(next.pendingT)
        invariant EventsAreSorted(curr.pendingTS)
        invariant EventsAreSorted(curr.pendingS)
        invariant EventsAreSorted(curr.pendingW)
        invariant EventsAreSorted(curr.pendingT)
        invariant StateTypeChecks(next)
        invariant StateTypeChecks(curr)
        invariant |curr.workers| == |curr.workersCMView|
        invariant |next.workers| == |next.workersCMView|
        invariant next.pendingTS == s.pendingTS
        invariant curr.pendingTS == s.pendingTS
        invariant 0 < |next.workers| && 0 < |next.workersCMView|
        invariant 0 < |curr.workers| && 0 < |curr.workersCMView|
        invariant curr.pendingS == next.pendingS
        
        invariant forall i :: 0 <= i <= curr.pendingTS.Length - 1 ==> 0 <= curr.pendingTS[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= curr.pendingS.Length - 1 ==> 0 <= curr.pendingS[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= curr.pendingW.Length - 1 ==> 0 <= curr.pendingW[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= curr.pendingT.Length - 1 ==> 0 <= curr.pendingT[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingTS.Length - 1 ==> 0 <= next.pendingTS[i].location <= |next.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingS.Length - 1 ==> 0 <= next.pendingS[i].location <= |next.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingW.Length - 1 ==> 0 <= next.pendingW[i].location <= |next.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingT.Length - 1 ==> 0 <= next.pendingT[i].location <= |next.workers| - 1
        
        invariant forall i :: 0 <= i <= curr.pendingTS.Length - 1 ==> curr.pendingTS[i].evType == TriggerSleep
        invariant forall i :: 0 <= i <= curr.pendingS.Length - 1 ==> curr.pendingS[i].evType == Sleep
        invariant forall i :: 0 <= i <= curr.pendingW.Length - 1 ==> curr.pendingW[i].evType == Wakeup
        invariant forall i :: 0 <= i <= curr.pendingT.Length - 1 ==> curr.pendingT[i].evType == Timeout
        invariant forall i :: 0 <= i <= next.pendingTS.Length - 1 ==> next.pendingTS[i].evType == TriggerSleep
        invariant forall i :: 0 <= i <= next.pendingS.Length - 1 ==> next.pendingS[i].evType == Sleep
        invariant forall i :: 0 <= i <= next.pendingW.Length - 1 ==> next.pendingW[i].evType == Wakeup
        invariant forall i :: 0 <= i <= next.pendingT.Length - 1 ==> next.pendingT[i].evType == Timeout

        invariant curr.numActive == getNumActive(curr.workers)
        invariant next.numActive == getNumActive(next.workers)
        {
            //curr := next;
            assert curr.pendingTS == s.pendingTS;
            assert 0 < |curr.workers| && 0 < |curr.workersCMView|;
            next := HandleWakeup(curr, curr.pendingW[cursorW], timeoutCM);
            assert next.pendingTS == curr.pendingTS;
            curr := next;
            cursorW := cursorW + 1;
        }
        curr := next;
        var cursorT := curr.cursorT;
        var indexSnapshot := curr.pendingT.Length;
        while cursorT <= indexSnapshot - 1 && curr.time == curr.pendingT[cursorT].time
        decreases indexSnapshot - cursorT
        invariant indexSnapshot <= curr.pendingT.Length
        invariant cursorT == curr.cursorT
        invariant 0 <= cursorT <= curr.pendingT.Length
        invariant 0 <= cursorW <= curr.pendingW.Length
        invariant 0 <= cursorS <= curr.pendingS.Length
        invariant 0 <= cursorTS <= curr.pendingTS.Length
        invariant 0 <= cursorT <= next.pendingT.Length
        invariant 0 <= cursorW <= next.pendingW.Length
        invariant 0 <= cursorS <= next.pendingS.Length
        invariant 0 <= cursorTS <= next.pendingTS.Length
        invariant 0 <= curr.cursorTS <= curr.pendingTS.Length
        invariant 0 <= curr.cursorS <= curr.pendingS.Length
        invariant 0 <= curr.cursorW <= curr.pendingW.Length
        invariant 0 <= curr.cursorT <= curr.pendingT.Length
        invariant 0 <= next.cursorTS <= next.pendingTS.Length
        invariant 0 <= next.cursorS <= next.pendingS.Length
        invariant 0 <= next.cursorW <= next.pendingW.Length
        invariant 0 <= next.cursorT <= next.pendingT.Length
        invariant EventsAreSorted(next.pendingTS)
        invariant EventsAreSorted(next.pendingS)
        invariant EventsAreSorted(next.pendingW)
        invariant EventsAreSorted(next.pendingT)
        invariant EventsAreSorted(curr.pendingTS)
        invariant EventsAreSorted(curr.pendingS)
        invariant EventsAreSorted(curr.pendingW)
        invariant EventsAreSorted(curr.pendingT)
        invariant StateTypeChecks(next)
        invariant StateTypeChecks(curr)
        invariant |curr.workers| == |curr.workersCMView|
        invariant |next.workers| == |next.workersCMView|
        invariant next.pendingTS == s.pendingTS
        invariant curr.pendingTS == s.pendingTS
        invariant 0 < |next.workers| && 0 < |next.workersCMView|
        invariant 0 < |curr.workers| && 0 < |curr.workersCMView|
        
        invariant forall i :: 0 <= i <= curr.pendingTS.Length - 1 ==> 0 <= curr.pendingTS[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= curr.pendingS.Length - 1 ==> 0 <= curr.pendingS[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= curr.pendingW.Length - 1 ==> 0 <= curr.pendingW[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= curr.pendingT.Length - 1 ==> 0 <= curr.pendingT[i].location <= |curr.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingTS.Length - 1 ==> 0 <= next.pendingTS[i].location <= |next.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingS.Length - 1 ==> 0 <= next.pendingS[i].location <= |next.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingW.Length - 1 ==> 0 <= next.pendingW[i].location <= |next.workers| - 1
        invariant forall i :: 0 <= i <= next.pendingT.Length - 1 ==> 0 <= next.pendingT[i].location <= |next.workers| - 1
        
        invariant forall i :: 0 <= i <= curr.pendingTS.Length - 1 ==> curr.pendingTS[i].evType == TriggerSleep
        invariant forall i :: 0 <= i <= curr.pendingS.Length - 1 ==> curr.pendingS[i].evType == Sleep
        invariant forall i :: 0 <= i <= curr.pendingW.Length - 1 ==> curr.pendingW[i].evType == Wakeup
        invariant forall i :: 0 <= i <= curr.pendingT.Length - 1 ==> curr.pendingT[i].evType == Timeout
        invariant forall i :: 0 <= i <= next.pendingTS.Length - 1 ==> next.pendingTS[i].evType == TriggerSleep
        invariant forall i :: 0 <= i <= next.pendingS.Length - 1 ==> next.pendingS[i].evType == Sleep
        invariant forall i :: 0 <= i <= next.pendingW.Length - 1 ==> next.pendingW[i].evType == Wakeup
        invariant forall i :: 0 <= i <= next.pendingT.Length - 1 ==> next.pendingT[i].evType == Timeout

        invariant curr.numActive == getNumActive(curr.workers)
        invariant next.numActive == getNumActive(next.workers)
        {
            //curr := next;
            assert curr.pendingTS == s.pendingTS;
            assert 0 < |curr.workers| && 0 < |curr.workersCMView|;
            next := HandleTimeout(curr, curr.pendingT[cursorT], timeoutCM, tSleep, tWakeup, minWorkers);
            assert next.pendingTS == curr.pendingTS;
            assert curr.pendingT.Length <= next.pendingT.Length;
            assert curr.pendingS.Length <= next.pendingS.Length;
            assert curr.pendingW.Length <= next.pendingW.Length;
            curr := next;
            cursorT := cursorT + 1;
        }
        //assert 0 <= next.cursorTS <= next.pendingTS.Length;
        s' := State(s.time + 1, next.workers, next.workersCMView, next.numActive, next.pendingTS, next.pendingS, next.pendingW, next.pendingT, cursorTS, cursorS, cursorW, cursorT);
    }
}