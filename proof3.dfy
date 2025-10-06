include "model3.dfy"
include "lemmas3.dfy"

module proof {
    import opened Model3
    import opened Lemmas3

    method Stabilization(initState: State, minWorkers: nat, timeoutCM: nat, tSleep: nat, tWakeup: nat)
    requires StateTypeChecks(initState)
    requires IsValidInitialConfig(initState, minWorkers, timeoutCM, tSleep, tWakeup)
    requires IsStabilizingScheduler(timeoutCM, tSleep, tWakeup)
    {
        var curr := initState;
        var next := initState;

        if next.pendingTS.Length != 0 {
            
            assert next.pendingTS.Length > 0;
            assert next.time == curr.time;
            //assert StateTypeChecks(next);

            while next.pendingTS[next.pendingTS.Length - 1].time - next.time >= 0
            invariant next.pendingTS.Length > 0
            invariant curr != next ==> Next(curr, next, timeoutCM, tSleep, tWakeup)
            invariant curr.pendingTS == next.pendingTS
            invariant curr != next ==> curr.time < next.time
            invariant StateTypeChecks(next)
            invariant EventsAreSorted(next.pendingTS)
            invariant EventsAreSorted(next.pendingS)
            invariant EventsAreSorted(next.pendingW)
            invariant EventsAreSorted(next.pendingT)
            invariant |next.workers| == |next.workersCMView|
            decreases next.pendingTS[next.pendingTS.Length - 1].time - next.time
            {
                curr := next;
                next := TakeStep(curr, minWorkers, timeoutCM, tSleep, tWakeup);
                assert curr.time < next.time;
            }
        }

        curr := next;
        while next.numActive < minWorkers
        {
            curr := next;
            next := TakeStep(curr, minWorkers, timeoutCM, tSleep, tWakeup);
        }
    }
}